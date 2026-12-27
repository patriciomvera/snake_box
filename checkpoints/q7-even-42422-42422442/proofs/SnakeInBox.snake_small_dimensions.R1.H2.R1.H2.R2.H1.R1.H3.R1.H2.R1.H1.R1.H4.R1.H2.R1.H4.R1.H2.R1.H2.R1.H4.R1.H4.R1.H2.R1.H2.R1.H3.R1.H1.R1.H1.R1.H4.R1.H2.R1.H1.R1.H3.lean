import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s28431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 7305649324896429572116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 738675560569667598) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 130857722904632) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87420906365067) (lf 1135006073083625524) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 10402431014) (lf 2056413) (lf 2056413)) (lf 17114800353)) (node (node (lf 10256777044238822162438) (lf 139647641436176) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 6420241649148895789096) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 138005085749364) (lf 1925349) (lf 1925349)) (lf 3424565))) (node (node (node (lf 1335435) (lf 783705503086960656) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 95668115193886) (lf 30239724216359) (lf 30239724216359)) (node (lf 118760746303624) (lf 1117004865827618892) (lf 118760746303624) (lf 118760746303624)) (node (lf 16309182643) (lf 7305739397988488773654) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 107212853329948) (lf 13624254603) (lf 13624254603)) (node (lf 532527) (lf 112162400469046) (lf 532527) (lf 532527)) (node (lf 65426915254295) (lf 85222083575828) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872496543863466033208) (lf 130857723166808) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1140973581) (lf 918844288233209928) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 1286299) (lf 6715371526736136437776) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 7822230227550390878248) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 7969624018563054534664) (lf 7852564517) (lf 7852564517)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 100066832859176) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960038027404) (lf 1130504670667014152) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028053) (lf 130852889870372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95117487743115) (lf 1008913530189774888) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 139650862661696) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 828747553654112278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712016089)) (node (node (lf 12013707411) (lf 117653516173347) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 954848888547295260) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338135) (lf 138003205521476) (lf 6510338135) (lf 6510338135)) (lf 3440907)) (node (node (lf 10551816850382935736334) (lf 7379481334988652527632) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 963862685006020648) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 1108015259832991752) (lf 16577847527) (lf 16577847527)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 6510190665) (lf 698136016963354636) (lf 6510190665) (lf 6510190665)) (node (lf 69827109511255) (lf 130857454305316) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7527046280383705464964) (lf 1144008874291871788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 14362001486) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 90170355908644) (lf 136903762043093) (lf 136903762043093)) (lf 16980484317)) (node (node (lf 117108525670533) (lf 85771570872336) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 9371702681051725103134) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 138004682817606) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3359007)) (node (node (lf 15101075601) (lf 864770298527350800) (lf 15101075601) (lf 15101075601)) (node (lf 97926681115943860034904130) (lf 1144008871808450604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925227) (lf 7305649321597894688782) (lf 1925227) (lf 1925227)) (lf 3195235)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 105563585773596) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 7896107283534492270646) (lf 5973286983) (lf 5973286983)) (node (lf 1144045712696983726) (lf 9002839851673342902292) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110512261111941) (lf 17046986878) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458745999) (lf 100067638165556) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632900) (lf 85221681168398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 127556636950596) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938927759) (lf 963870386754863158) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638307581975) (lf 6198817663272125448220) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056415) (lf 118757658394662) (lf 2056415) (lf 2056415)) (lf 16980582593)) (node (node (lf 100615985488007) (lf 7379400270195359711248) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 774711500119310376) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 16846274796) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 819744752043212816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 109961766567966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983368) (lf 1144031961552699470) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727597867093) (lf 9002902903167637831702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 368681) (lf 123157516910646) (lf 368681) (lf 368681)) (node (lf 135804653084887) (lf 85222083821588) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775554793) (lf 135255904059510) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957193) (lf 963880284506996808) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 8264952078723155656732) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 138004280049720) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1286173) (lf 756683907470262288) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9297978760649094119464) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 101166412497032) (lf 11274928168) (lf 101166412497032) (lf 101166412497032)) (node (lf 129757137707148) (lf 1130512367248523272) (lf 129757137707148) (lf 129757137707148)) (node (lf 136905641074869) (lf 1044936279626022948) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552835723) (lf 783720904101576748) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 1130512368188047382) (lf 53332287348809) (lf 53332287348809)) (lf 9187586568371679461560)) (node (node (lf 14161436819) (lf 139651063988302) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184553) (lf 9371900838335818137628) (lf 136902151184553) (lf 136902151184553)) (node (lf 6376054863) (lf 16846258244) (lf 6376054863) (lf 6376054863)) (lf 3244301)) (node (node (lf 86441664369572064459407374) (lf 9150368766067990708240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 738667307253137420) (lf 136904835915945) (lf 136904835915945)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 1335374) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 123156845821996) (lf 4094009381) (lf 4094009381)) (node (lf 794697) (lf 828747552983023628) (lf 794697) (lf 794697)) (node (lf 113038991888536552793096246) (lf 1098979471933243430) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 900815593925050414) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 17046683726) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930377) (lf 972867689868099620) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884832141374)) (node (node (lf 954848892909928580) (lf 95667175669776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 7822239229252087496734) (lf 1466539) (lf 1466539)) (node (lf 15101321433) (lf 127557845606488) (lf 15101321433) (lf 15101321433)) (lf 3178789)) (node (node (lf 1008911880251736208) (lf 8265042144118633463824) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1630279) (lf 864786791201767470) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1071946880797409294) (lf 16040943819) (lf 16040943819)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899512329) (lf 9298113881832055013440) (lf 4899512329) (lf 4899512329)) (node (lf 1144045712696983726) (lf 738672804811276310) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7379454313395251101828) (lf 878288799225069596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 12080234548) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679573217428) (lf 129752775114766) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9150697582724241866934) (lf 15973810244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 711647915559436422) (lf 1135007172595253302) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669463) (lf 7822131141761518780444) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 15838961702) (lf 1728667) (lf 1728667)) (lf 139654890193088)) (node (node (lf 819742003734659206) (lf 7084261372214724771856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980123837) (lf 7084333443002902364200) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 135255769178230) (lf 1990891) (lf 1990891)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 963859940119330832) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 117658348077086) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 698136016694919176) (lf 13758980235) (lf 13758980235)) (node (lf 112434676557187077582258228) (lf 1108013061749260310) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 42333143965709) (lf 1008895937332641822) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362412049) (lf 109964048269376) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 129752775163924) (lf 135804116164807) (lf 135804116164807)) (lf 136905775456441)) (node (node (lf 79724190736521) (lf 112161125417036) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023605) (lf 9297978754052024352796) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 138004682702904) (lf 16980386013) (lf 16980386013)) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 9297915697060171284496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 900812289685913640) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 828737102790721544) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 11677491246) (lf 1543577607) (lf 1543577607)) (node (lf 127555698237576) (lf 136350717116456) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510207053) (lf 138004279656456) (lf 6510207053) (lf 6510207053)) (node (lf 134705544077493) (lf 127554355232804) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112710479126669) (lf 878307491996762156) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 13690847308) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 129752775180310) (lf 66526963769429) (lf 66526963769429)) (lf 2089211)) (node (node (lf 29139004465157) (lf 1117010368419266646) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 9298275991627431346204) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 135250333057092) (lf 6375989279) (lf 6375989279)) (lf 3195157)) (node (node (lf 12953313437) (lf 810727102998806544) (lf 12953313437) (lf 12953313437)) (node (lf 1581241) (lf 9297969755648862617644) (lf 1581241) (lf 1581241)) (node (lf 128108474212521) (lf 1044925282898968588) (lf 128108474212521) (lf 128108474212521)) (lf 3490139))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 98967723868206) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 127553751842828) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672231) (lf 135255768875046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 43432789794827) (lf 107214061289518) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454554312) (lf 129753379201060) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17114783967)) (node (node (lf 954862087519248516) (lf 109960827043856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056363) (lf 7822320294045380313118) (lf 2056363) (lf 2056363)) (node (lf 1843417) (lf 130856380489816) (lf 1843417) (lf 1843417)) (lf 3162407)) (node (node (lf 303139) (lf 1008885487811280912) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9298059828740921819182) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639725) (lf 828740401325604878) (lf 139104127639725) (lf 139104127639725)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 138548935098396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119310502125705) (lf 7896161336625625464904) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 7969732112650693017622) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 3154485265) (lf 138550545711156) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269854716052) (lf 698140415546802196) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 66528440164409) (lf 1108013064970485830) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 783713206178758790) (lf 963877535526600768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 138005219033126) (lf 6510321749) (lf 6510321749)) (lf 138555109933248)) (node (node (lf 963870386419851398) (lf 9150296708473952649232) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 8264925063722461151272) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 138005085798516) (lf 1990819) (lf 1990819)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 3825541157) (lf 139648580960286) (lf 3825541157) (lf 3825541157)) (node (lf 5167947789) (lf 1130493675550572552) (lf 5167947789) (lf 5167947789)) (node (lf 136905641320629) (lf 90164517191716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217805837) (lf 783718705078321192) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908652483279650832) (lf 117660629778496) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 8191327264458147414166) (lf 738675561106538518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712114361)) (node (node (lf 79724123619464) (lf 1117004865827602499) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719541) (lf 7527172387765978988572) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1130538758749208632) (lf 14832803997) (lf 14832803997)) (lf 3227913)) (node (node (lf 103914386137229) (lf 7527046280379342618640) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 127552476184584) (lf 6912794663) (lf 6912794663)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 647241) (lf 138004682309640) (lf 647241) (lf 647241)) (node (lf 9150688575524852891828) (lf 1071965573971755044) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 112711552835717) (lf 954870334929666092) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 136353133035596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495457864) (lf 90170355662884) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1711436586065756220)) (node (node (lf 99516339626131) (lf 1144050655733727352) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 7527028273677414498334) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 127556637646918) (lf 15101321375) (lf 15101321375)) (lf 3375389)) (node (node (lf 15101075615) (lf 7379517363785671557136) (lf 15101075615) (lf 15101075615)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 1049465172316979368) (lf 6051207674188580175886) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 15033172035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 112161863598126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 130852286726156) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440055) (lf 1044953873154506808) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 81605370651179753903570950) (lf 918841538447507508) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 1130537657895387172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 47832446984211) (lf 117657408552976) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 9150539910550412492830) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 16846258408) (lf 843843) (lf 843843)) (lf 3309863)) (node (node (lf 1351843) (lf 9298113855443775946768) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 7822284277342989189172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497500845) (lf 6789077440436839301140) (lf 130307497500845) (lf 130307497500845)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 8265042163909842763828) (lf 4899528773) (lf 4899528773)) (node (lf 140203773485231) (lf 828743699055034388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110512261111943) (lf 16912449603) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468903) (lf 136351119769646) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 85221680922638) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 1108015263054217272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96216999387275) (lf 1144013272338382900) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508519) (lf 138555109113976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 16844881958) (lf 1810587) (lf 1810587)) (lf 17114800321)) (node (node (lf 100615985488019) (lf 6198808649475800924176) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 7084324435803647606824) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 135255500742774) (lf 1990885) (lf 1990885)) (lf 3522869))) (node (node (node (lf 1597579) (lf 783715955024183312) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 98966650126366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325832) (lf 1135019264605536332) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224480056519836713138) (lf 7969822184643240591382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 385041) (lf 12214452278) (lf 385041) (lf 385041)) (node (lf 47834326425623) (lf 137998641709076) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264353848) (lf 1108015265201700952) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1140973577) (lf 109962102161480) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 774704903049543708) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 972878684984377400) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 1302683) (lf 7084306408210998558736) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 7379517376979811090472) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7969633025762309292040) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (node (lf 129756131049612) (lf 85221278515208) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104933028021) (lf 1098968476816818212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112709673787531) (lf 1116985077504344104) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 13422411848) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130504671606538262) (lf 1777753) (lf 1777753)) (lf 16712016057)) (node (node (lf 14161191059) (lf 117658683621454) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703145) (lf 963856087936253980) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338127) (lf 15570526276) (lf 6510338127) (lf 6510338127)) (lf 3457291)) (node (node (lf 10551960965571011592206) (lf 7527055287578597376016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 1008898681950814248) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 11543363628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630857) (lf 698140415009931276) (lf 630857) (lf 630857)) (node (lf 69827109511223) (lf 1099005863434027044) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7527046286980976582794) (lf 864786796906020910) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322573477) (lf 15033172046) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509769) (lf 137999715696676) (lf 123709622509769) (lf 123709622509769)) (lf 9335178535360133824700)) (node (node (lf 117110136348821) (lf 86871082516496) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 9297933719155262193694) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1098987171132375110) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 105563720745104) (lf 9150449830861283524624) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926090784102505085681668) (lf 9372080991117006307372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960235) (lf 7969732108252646506510) (lf 16040960235) (lf 16040960235)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 109961632350236) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528713) (lf 9298059833138968330294) (lf 4899528713) (lf 4899528713)) (node (lf 131407344877742) (lf 9076626827968315326484) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 110512261177481) (lf 17046683715) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465350082702) (lf 105565196386356) (lf 104465350082702) (lf 104465350082702)) (node (lf 102762974726248130400632852) (lf 891797947900542990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363734) (lf 1098987168514752580) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96217938911371) (lf 963877534855512118) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 6346391615862070296604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 138003205521446) (lf 1826971) (lf 1826971)) (lf 16980385985)) (node (node (lf 118208171532423) (lf 9297861653864642740240) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107741) (lf 8264916056523206393896) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 134156257550452) (lf 1990887) (lf 1990887)) (lf 3522871))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 112160789856286) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1135030259721961550) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 1044953870872805398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957888523) (lf 918823944785068062) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362444817) (lf 136351656640566) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 1130522263658627092) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130793) (lf 1108019664590389364) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140957193) (lf 1135017070347386952) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023607) (lf 7084369465202851627036) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 129754721378360) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 7822176171160722800656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1044925282630533128) (lf 16443613413) (lf 16443613413)) (lf 3195205))) (node (node (node (lf 738671712145571973) (lf 11543273516) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 127555698237604) (lf 116559507521576) (lf 127555698237604) (lf 127555698237604)) (node (lf 5302181903) (lf 972862740790706184) (lf 5302181903) (lf 5302181903)) (node (lf 139104664461525) (lf 9076626836764408348708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95117487743109) (lf 810742501865848876) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1130522263792844822) (lf 66526963769431) (lf 66526963769431)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 1117009266760155220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 9150548916650155622428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523604055) (lf 15973179460) (lf 8523604055) (lf 8523604055)) (lf 3162383)) (node (node (lf 10671546511) (lf 9297942718657935556624) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 9298167911833444024360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108608430249) (lf 6789140486433576091660) (lf 128108608430249) (lf 128108608430249)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 136350985551916) (lf 3020201997) (lf 3020201997)) (node (lf 598033) (lf 85221546950668) (lf 598033) (lf 598033)) (node (lf 140204444672243) (lf 1107986671322202150) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 25840603766799) (lf 918829992434565166) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 117661971955796) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638600) (lf 1130522264732368932) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 14093884496544902398014)) (node (node (lf 954862087519248530) (lf 98965710602256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 138004280311896) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 123158188507280) (lf 9298077826646756917264) (lf 123158188507280) (lf 123158188507280)) (node (lf 47834058006599) (lf 8265006131814288850990) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 9002749776382260445198) (lf 16040943787) (lf 16040943787)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 117658213859356) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 9298276011418640646208) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 6789140491931134230550) (lf 7986913395) (lf 7986913395))) (node (node (lf 900812293645844612) (lf 756694358065217564) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130854635823246) (lf 117659824472116) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002018649834406036) (lf 130852286742542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957162926262) (lf 135255768875076) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 783705509597364358) (lf 1144014371850010678) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418967) (lf 8264852999531353325596) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 15973179430) (lf 2056395) (lf 2056395)) (lf 1144052860462039232)) (node (node (lf 963857191810515078) (lf 7379409277394614468624) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 135255768916086) (lf 1925315) (lf 1925315)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 123155906297886) (lf 3825541159) (lf 3825541159)) (node (lf 1053954476615417994) (lf 698139315229851656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 112434676557187076642734132) (lf 1108015260772515862) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 42334217707533) (lf 1134996726899245086) (lf 42334217707533) (lf 42334217707533)) (node (lf 532521) (lf 112163071557696) (lf 532521) (lf 532521)) (node (lf 135804653068487) (lf 130852286791700) (lf 135804653068487) (lf 135804653068487)) (lf 136905775325369)) (node (node (lf 9731956877) (lf 112163272900684) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 864776895597117468) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101304989) (lf 1098979474550980664) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 10537312397) (lf 6420241635954756255760) (lf 10537312397) (lf 10537312397)) (node (lf 8523341855) (lf 7822320299542938452008) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 1044936277746974728) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 138549740404776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 647245) (lf 129752775065608) (lf 647245) (lf 647245)) (node (lf 9298276040563618513108) (lf 7969885242734605287460) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 112711552868493) (lf 918828892922937388) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865737) (lf 130852286808086) (lf 66526426865737) (lf 66526426865737)) (lf 2056435)) (node (node (lf 46731190509573) (lf 1135024764781297750) (lf 46731190509573) (lf 46731190509573)) (node (lf 516147) (lf 6346436652957855711262) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 138005219033156) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 15100797085) (lf 7822230214356251344912) (lf 15100797085) (lf 15100797085)) (node (lf 565315) (lf 7379517379178834346028) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 828739301813977100) (lf 136904835670185) (lf 136904835670185)) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 14362632278) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 100067235512366) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 138004279689228) (lf 16309199059) (lf 16309199059)) (node (lf 140204444672215) (lf 127555697410104) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43432789794823) (lf 954870335063883822) (lf 43432789794823) (lf 43432789794823)) (node (lf 6936804533563976614036) (lf 139652204838996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 138004548321316) (lf 778333) (lf 778333)) (lf 17114783935)) (node (node (lf 1237015) (lf 112159850332176) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 9298059819944828796958) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 138004682965080) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 319523) (lf 1116971880478785552) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 918829986730311726) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307900154029) (lf 1108015260235644942) (lf 130307900154029) (lf 130307900154029)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 878287698908119056) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 8265096218100487585864) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662515) (lf 1044925283570057238) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 385069) (lf 139650057355316) (lf 385069) (lf 385069)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1108015263993741382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 1135014321366990912) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 7527028272577902870556) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321741) (lf 101165472186424) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 9297870661063897497616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 6715425583125804515368) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 135255903395958) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 94569274638376) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871693) (lf 85221278269448) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 891802890870767652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81000833945388945089052676) (lf 810740302842593320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1130493676490096662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641238745)) (node (node (lf 1204243) (lf 1117004870861127756) (lf 1204243) (lf 1204243)) (node (lf 101717107974313) (lf 8265042150715703230492) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353229) (lf 108862053597252) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 121506572181645) (lf 9297933711458680799248) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 918826688195428392) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463)) (lf 3260743))) (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 794703) (lf 1098963530357309448) (lf 794703) (lf 794703)) (node (lf 9298262528114529304756) (lf 9002902910864219226148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112711552966797) (lf 963864889196724268) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 138552156323916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987481672) (lf 137999715450916) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 14020088513050675216444)) (node (node (lf 117108525670547) (lf 1144050657881211000) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 756691604051656734) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 138004280164422) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 12953297041) (lf 7527091316375616405520) (lf 12953297041) (lf 12953297041)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 9150634525732254580904) (lf 738668406764765198) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145))) (node (node (node (lf 9740205152083120300038) (lf 15033983072) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674252) (lf 11677581358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 1098963530625744908) (lf 16309182611) (lf 16309182611)) (node (lf 136905775308983) (lf 1062968271663988792) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 81605370723237347941498886) (lf 954862087988478004) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130538757407031332) (lf 1827037) (lf 1827037)) (lf 17114833145)) (node (node (lf 47830836371463) (lf 123154966773776) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 9371900839435329765406) (lf 4362575917) (lf 4362575917)) (node (lf 843811) (lf 15973810331) (lf 843811) (lf 843811)) (lf 3326247)) (node (node (lf 1400995) (lf 9298275985030361579536) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 8265006135112823734324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127393965) (lf 9002686729286012026900) (lf 139104127393965) (lf 139104127393965)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 98966515908636) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 7527172402059630149686) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452463) (lf 1098959680723795988) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154436111) (lf 138550143057966) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 828747553117241358) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 9076897063737167347768) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 87420906365063) (lf 878307492667850806) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508503) (lf 139654620758136) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 108862053597222) (lf 1827027) (lf 1827027)) (lf 17114603713)) (node (node (lf 118208171532435) (lf 6346382602065745772560) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 7379472340983537303592) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 138005219967094) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 1335443) (lf 783705504496336912) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 100066161770526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258696) (lf 1144030862041055310) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007157) (lf 9076626829067826954262) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 1144003926019784732) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 116560447045686) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 828747553519894548) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988130136120) (lf 9076897081329353392216) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 1140973577) (lf 109964249645128) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813353) (lf 9297933718055750565916) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 1130522266074546232) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 1269907) (lf 7379454313390888255504) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 819747496393097256) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 1044913188002447368) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 137997836648456) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641205973) (lf 1107975676205776932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95118293049483) (lf 1134999476013858856) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 116561655005256) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 85222218039318) (lf 53332287348821) (lf 53332287348821)) (lf 16711884985)) (node (node (lf 12013723795) (lf 123158389325902) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 1134992876326469660) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523620447) (lf 16846225476) (lf 8523620447) (lf 8523620447)) (lf 3178765)) (node (node (lf 10551960982613777399830) (lf 783705505234534416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 1116985074618318888) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 7969633027961332547596) (lf 16577781959) (lf 16577781959)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 13691805772) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 794701) (lf 738675560435449868) (lf 794701) (lf 794701)) (node (lf 66528440148023) (lf 1108015261712039972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7527046286980775231620) (lf 878307492130979886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 16643981390) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622493385) (lf 891802896575283236) (lf 123709622493385) (lf 123709622493385)) (lf 2089087)) (node (node (lf 117110136283269) (lf 92368640737296) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 7379481342685233922078) (lf 1564827) (lf 1564827)) (node (lf 6510321753) (lf 1107994370387132486) (lf 6510321753) (lf 6510321753)) (lf 3440927)) (node (node (lf 123155906789520) (lf 7527172381168909221904) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926681079912863791333380) (lf 7379508373079091216430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 1044925283033186318) (lf 15906726091) (lf 15906726091)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 112160655638556) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964745) (lf 918839882334961728) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654017663150) (lf 1099005862360285204) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 756683911430455428) (lf 17047249022) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130854635823274) (lf 109963242962996) (lf 130854635823274) (lf 130854635823274)) (node (lf 134704738771093) (lf 127553751859214) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957968363702) (lf 127557845057604) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96217938911367) (lf 1116992774085738550) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 7379409283991684235292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 15570526246) (lf 1728715) (lf 1728715)) (lf 16711950529)) (node (node (lf 118209782210711) (lf 6420178585559972954128) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 9297933724652820332584) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 138005085782132) (lf 1892547) (lf 1892547)) (lf 3178809))) (node (node (node (lf 872488965) (lf 918813493921341456) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 10603839518) (lf 2751782949) (lf 2751782949)) (node (lf 5302214667) (lf 1144052852273938510) (lf 5302214667) (lf 5302214667)) (node (lf 66528305913909) (lf 9002983967960930648086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42333143932939) (lf 89620801503262) (lf 42333143932939) (lf 42333143932939)) (node (lf 532525) (lf 138550679928886) (lf 532525) (lf 532525)) (node (lf 119311441649815) (lf 127553751908372) (lf 119311441649815) (lf 119311441649815)) (lf 16712130777)) (node (node (lf 139277) (lf 1144024267454660680) (lf 139277) (lf 139277)) (node (lf 66524279136297) (lf 7379517370382741323804) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 138004548485176) (lf 15101305045) (lf 15101305045)) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 8264898028930557345808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 8265006128515753967656) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 828737101985267720) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (node (lf 127554691563656) (lf 117659019165736) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322848423038629232654) (lf 1130522262853320712) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664461493) (lf 891802890871013412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787525) (lf 819749701120606252) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 127553751924758) (lf 66526426882121) (lf 66526426882121)) (lf 1040507)) (node (node (lf 1220629) (lf 1135023665269669972) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780456) (lf 9298122869240100470812) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6376054815) (lf 16846274628) (lf 6376054815) (lf 6376054815)) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 6715425569931664982032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 783720898397323308) (lf 1581247) (lf 1581247)) (node (lf 136904835899593) (lf 7305649320498383061004) (lf 136904835899593) (lf 136904835899593)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 1597518) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 794641) (lf 891797947766325260) (lf 794641) (lf 794641)) (node (lf 136905775538391) (lf 127557845057574) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43432789811215) (lf 918841538044854318) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 123159530176596) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570708) (lf 127554355945508) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1720444884831944766)) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 9371765731446508404766) (lf 2056371) (lf 2056371)) (node (lf 15101305049) (lf 129756868862040) (lf 15101305049) (lf 15101305049)) (lf 3309861)) (node (node (lf 123158188490896) (lf 954842291477528592) (lf 123158188490896) (lf 123158188490896)) (node (lf 98531217785703672605851654) (lf 9150449847353957941294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 9076536752677232869390) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 123155772080156) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286921) (lf 918844280381472840) (lf 5973286921) (lf 5973286921)) (node (lf 111830139851395719213236274) (lf 738672806824542230) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 900812294115631238) (lf 878294296783290396) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260750) (lf 123157382692916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070630109332) (lf 138004682358798) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9372058511608756486326) (lf 1044953874094030918) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 783713206245908618) (lf 1144021519950659638) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855785096552530070) (lf 9297870667660967264284) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1663131) (lf 134150821412902) (lf 1663131) (lf 1663131)) (lf 139654889996480)) (node (node (lf 963870386419851410) (lf 7526983229984559317008) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058205) (lf 7527055300772736909352) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 138005219999862) (lf 1925283) (lf 1925283)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 136350046027806) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 698140414741495816) (lf 1679437) (lf 1679437)) (node (lf 139104933028083) (lf 9076897045045469675542) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 24740957888517) (lf 1144003926154002462) (lf 24740957888517) (lf 24740957888517)) (node (lf 335889) (lf 12885540928) (lf 335889) (lf 335889)) (node (lf 135804116066455) (lf 1130537656821645332) (lf 135804116066455) (lf 135804116066455)) (lf 16712114409)) (node (node (lf 9731956873) (lf 954875284275494988) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023593) (lf 8265006121918684200988) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804045) (lf 1130537659237564472) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 12684861581) (lf 6715389541134645952528) (lf 12684861581) (lf 12684861581)) (node (lf 12953575607) (lf 8265042157312772997160) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 891787497708224520) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (node (lf 5302231057) (lf 138004548091912) (lf 5302231057) (lf 5302231057)) (node (lf 9298276040563618513076) (lf 1044943976207532068) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95118293049477) (lf 918841537910636588) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 117661435084876) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769417) (lf 138004682424342) (lf 66526963769417) (lf 66526963769417)) (lf 2056427)) (node (node (lf 46732801187861) (lf 1144031964036055126) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 6715371534432717832222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 972886381565771846) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 12953313425) (lf 9150395787665754980368) (lf 12953313425) (lf 12953313425)) (node (lf 581699) (lf 864785691690139692) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 1108015260101427212) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 14362894422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 105564793733166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 129752775098380) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672183) (lf 7969885253729721565240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43433863667727) (lf 1116988373153112110) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 130852890828836) (lf 761939) (lf 761939)) (lf 17114718431)) (node (node (lf 30238650327059) (lf 9664315408) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 963857187447881758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 1130538760896692312) (lf 942181) (lf 942181)) (lf 3227943)) (node (node (lf 352291) (lf 1134986279256702992) (lf 352291) (lf 352291)) (node (lf 127007083520135) (lf 7379517383576880857140) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590605) (lf 6051207677487115059220) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 756694357259911184) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 92369580261406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906121) (lf 9298167929425630068808) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880275) (lf 9002749780780306956310) (lf 16577880275) (lf 16577880275))) (node (node (lf 80396297311661228071944203) (lf 878307490923020316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 385065) (lf 105565330604086) (lf 385065) (lf 385065)) (node (lf 65426915254343) (lf 738675560972320788) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693419988264583256) (lf 9076897071433748742214) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 756690504540028956) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389402717) (lf 138001057873976) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 237595) (lf 6346436645261274316816) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 7379508369780556333096) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 138005220016246) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 137997836402696) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664576181) (lf 972867685371396132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017446539126980612) (lf 819747502097350696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 136352327729216) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 85222217793558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641238713)) (node (node (lf 1543675923) (lf 1135019269370642508) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 9371846795140289593372) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 138001997414468) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 6715398548333900709904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7822338313941447966760) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 1044953869933281288) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 6510206993) (lf 1107970729612066824) (lf 6510206993) (lf 6510206993)) (node (lf 9298276040562678857908) (lf 9076689887159191650340) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6346382602072256233604) (lf 1116987273641484332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593222676) (lf 139651667968076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509781) (lf 828752501791981604) (lf 123709622509781) (lf 123709622509781)) (lf 1711436586065559612)) (node (node (lf 117110136283283) (lf 1144052854756982908) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 8264898036627138740254) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 129755660902470) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 15100780689) (lf 7896026197850478526480) (lf 15100780689) (lf 15100780689)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 1117020816129196200) (lf 6789140487533087719438) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3514795))) (node (node (node (lf 9740205152083120300036) (lf 16644333688) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 116559910174766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 1107970729880502284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 9076770962947600744504) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 81605370723245044590043146) (lf 963869287243235380) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 9002857885867424645268) (lf 136354475212896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 101165472088102) (lf 1810643) (lf 1810643)) (lf 17114833121)) (node (node (lf 47832447049751) (lf 136349106503696) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 9371909846634584522782) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 16846274792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337)) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 9150449850652492824628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598604) (lf 9076473705580984451092) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 100066027552796) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 7822320307239519846454) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663206) (lf 1107966880112754708) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 110510650499205) (lf 17046683683) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 139649654702126) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1130504671069667342) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 972886377069330500) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96216999387271) (lf 900827140072210486) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 139654889193596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 138001997414438) (lf 1827019) (lf 1827019)) (lf 16980582625)) (node (node (lf 118209782145171) (lf 6420169578360718196752) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 7527046293573482151976) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 15973843099) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 1597587) (lf 878297594512916496) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258696) (lf 1135024762163740750) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 64329148440629) (lf 1044943975268007958) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7453250302387237781643) (lf 1144021518205829148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020234769) (lf 117659958689846) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130805) (lf 135255769809014) (lf 16712130805) (lf 16712130805))) (node (node (lf 139279) (lf 954873085252239432) (lf 139279) (lf 139279)) (node (lf 66524279136309) (lf 783712102304301084) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 127555698122808) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 1269899) (lf 7527028265980833103888) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 8264961092519480180776) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 738665108229881864) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 11543085091) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 112161460944936) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464460) (lf 891797947497889800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641205941) (lf 7305739405685070168100) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112710479093899) (lf 1144006675268616232) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 117661166649416) (lf 16308920467) (lf 16308920467)) (node (lf 66526426882133) (lf 137998776172566) (lf 66526426882133) (lf 66526426882133)) (lf 136904835801273)) (node (node (lf 14161207443) (lf 138551552344142) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280873) (lf 9298113862040845713436) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338079) (lf 15838961732) (lf 6510338079) (lf 6510338079)) (lf 3195149)) (node (node (lf 10551960982613777399822) (lf 7895990169053459496976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 1144006672785195048) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915977) (lf 6051207673089068548108) (lf 136904835915977) (lf 136904835915977)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 639011) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 117659287601196) (lf 3020251173) (lf 3020251173)) (node (lf 630801) (lf 85221546704908) (lf 630801) (lf 630801)) (node (lf 69826975031351) (lf 127555697311782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046286980976582788) (lf 900815587817930787) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 16912449614) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762026697) (lf 1130512369127571492) (lf 136903762026697) (lf 136903762026697)) (lf 1720444884832141406)) (node (node (lf 810733704834072708) (lf 94567664025616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 7379508364282998194206) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 1130538759688732742) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)) (node (node (lf 123158188507292) (lf 900799095546380304) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 1062939681542668302) (lf 15906726059) (lf 15906726059)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 10469621788) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973286981) (lf 9150539929242110165056) (lf 5973286981) (lf 5973286981)) (node (lf 139654017630382) (lf 1108015260638298132) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 900799099506311300) (lf 734173611149213724) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130853629149326) (lf 112162266251316) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269854716114) (lf 138004279705614) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968232630) (lf 1098997064119550020) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6420178585566483398790) (lf 1116999922186387510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 711654508266242076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 16846225446) (lf 2056403) (lf 2056403)) (lf 139654890193120)) (node (node (lf 118209782145159) (lf 6715326490739862650896) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 9371720700947792756776) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 135255768875035) (lf 1892515) (lf 1892515)) (lf 3211577))) (node (node (node (lf 1409359877) (lf 918841536031588368) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 116558836432926) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 68727329169461) (lf 9076770944255903072278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957921293) (lf 107212987547678) (lf 24740957921293) (lf 24740957921293)) (node (lf 368657) (lf 139650191573046) (lf 368657) (lf 368657)) (node (lf 135804250415255) (lf 138004279754772) (lf 135804250415255) (lf 135804250415255)) (lf 136905775456473)) (node (node (lf 139273) (lf 1144024269602144328) (lf 139273) (lf 139273)) (node (lf 35737953542185) (lf 819740899323330588) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 130854233006136) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 9150341744470226436112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 7527172394363048755240) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 127552475938824) (lf 16443547813) (lf 16443547813)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 123156577386536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231113) (lf 127553751810056) (lf 5302231113) (lf 5302231113)) (node (lf 139104664330421) (lf 972867685371641892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95118293082253) (lf 864785697394393132) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 139651399532616) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332425) (lf 138004279771158) (lf 53332287332425) (lf 53332287332425)) (lf 2072827)) (node (node (lf 46731190509587) (lf 1117010366271782998) (lf 46731190509587) (lf 46731190509587)) (node (lf 1116998273120764072) (lf 9150593952646429409308) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8523604047) (lf 134150821412932) (lf 8523604047) (lf 8523604047)) (lf 3244303)) (node (node (lf 10671595665) (lf 7379508356586416799760) (lf 10671595665) (lf 10671595665)) (node (lf 1581245) (lf 7084360466799689891884) (lf 1581245) (lf 1581245)) (node (lf 136904835899561) (lf 7969732107153134878732) (lf 136904835899561) (lf 136904835899561)) (lf 3277145))) (node (node (node (lf 891795199122014343) (lf 14228414548) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 130303739125925) (lf 139649520484396) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 972862741059141644) (lf 5839167571) (lf 5839167571)) (node (lf 136905775538359) (lf 134155988795430) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 25840603750411) (lf 95668451000366) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 138004279885860) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 17114783983)) (node (node (lf 7822230220957683957892) (lf 105562780467216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 900806792127774750) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 138004548747352) (lf 1843421) (lf 1843421)) (lf 3326245)) (node (node (lf 1335331) (lf 963849490866487312) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 900815588220796974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639757) (lf 127552878592014) (lf 139104127639757) (lf 139104127639757)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 136349911810076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107668906183) (lf 8265060189303468556360) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577896691) (lf 7305649325995941199894) (lf 16577896691) (lf 16577896691))) (node (node (lf 900812294115631236) (lf 774708756574732316) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362461229) (lf 136351522422836) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269653364884) (lf 1130538755930636302) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 9002983994349209714758) (lf 2039929) (lf 2039929))) (node (node (lf 783713206245908614) (lf 107215269249088) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287311026) (lf 6346436651858344083484) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956932425629850) (lf 135250333057062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139654621561024)) (node (node (lf 963870385950048390) (lf 711647911196475408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 783718699374067752) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 134156391768180) (lf 1990851) (lf 1990851)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 1144003925214478352) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 138549069316126) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 738675560167014408) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641320661) (lf 828752495148056612) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 42333143932933) (lf 774711505823563816) (lf 42333143932933) (lf 42333143932933)) (node (lf 532497) (lf 116561118134336) (lf 532497) (lf 532497)) (node (lf 9076798002144061571270) (lf 1130538756333289492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712114393)) (node (node (lf 9731940489) (lf 1008918479804039244) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 9298023790048298139676) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353237) (lf 1107986673805738040) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 14832345229) (lf 7379472327789397770256) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 972852292208853000) (lf 7986798631) (lf 7986798631)) (lf 3211591))) (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 95669054717996) (lf 3154485291) (lf 3154485291)) (node (lf 6510207049) (lf 130852286693384) (lf 6510207049) (lf 6510207049)) (node (lf 9298276040563618382004) (lf 1062958374717014052) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 112710479093893) (lf 107213927071788) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048137830297584173128) (lf 1130538756467507222) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 1135043456478969976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1130522267014070342) (lf 17114603743) (lf 17114603743)) (lf 3211543)) (node (node (lf 15100797073) (lf 9297969740255699828752) (lf 15100797073) (lf 15100797073)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 1117020816129425576) (lf 6051198666989325418510) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 15033172003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674276) (lf 109962840309806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 138004548124684) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440087) (lf 9076689898154307928120) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 81604190059559036492267526) (lf 1135014320159031342) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 136353804124246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 138004682539044) (lf 778323) (lf 778323)) (lf 17114718399)) (node (node (lf 47830836371475) (lf 116557896908816) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 1008893184392675358) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 15839592603) (lf 827427) (lf 827427)) (lf 3260711)) (node (node (lf 417827) (lf 9150539902853831098384) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 7896026217641687826484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127590573) (lf 675621310516346900) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983430) (lf 9372062992111659581512) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577880243) (lf 9076536757075279380502) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 4362461201) (lf 109963377180726) (lf 4362461201) (lf 4362461201)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583224) (lf 1108013066178445400) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1140973581) (lf 918844280247222307) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974220161174) (lf 8264898035527627112476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 891813891691561016) (lf 6510321693) (lf 6510321693)) (lf 3219847)) (node (node (lf 253979) (lf 6420223621556246741008) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1130538762775740532) (lf 7852564549) (lf 7852564549)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 98967321215016) (lf 3825541129) (lf 3825541129)) (node (lf 129757137707210) (lf 828747552714588168) (lf 129757137707210) (lf 129757137707210)) (node (lf 134706483601589) (lf 127554354987044) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86321394720907) (lf 918841537642201128) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 137998775926806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641107641)) (node (node (lf 10134659219) (lf 1144026466477916236) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 8265060165114212745244) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 118757658394692) (lf 16980353181) (lf 16980353181)) (lf 3326217)) (node (node (lf 1302559) (lf 7084333429808762830864) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8265060171711282511912) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 1099005861554978824) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 647185) (lf 1130538755527983112) (lf 647185) (lf 647185)) (node (lf 2023543) (lf 1044953871812329508) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 1135001675037114412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 14227767374) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764553) (lf 1130504672546062372) (lf 119311441764553) (lf 119311441764553)) (lf 16980549869)) (node (node (lf 99516339626117) (lf 1144052856904466556) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 9297915704756752678942) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 130855172530246) (lf 17114587295) (lf 17114587295)) (lf 3522845)) (node (node (lf 15101075613) (lf 9150404794865009737744) (lf 15101075613) (lf 15101075613)) (node (lf 1728707) (lf 1135001672419491884) (lf 1728707) (lf 1728707)) (node (lf 1117020815994978472) (lf 738668408778031118) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 117659421818926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 130857454469176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 81605370723245044590043142) (lf 1116991674574110772) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 138001057775654) (lf 1810635) (lf 1810635)) (lf 17114833089)) (node (node (lf 10256632915856606773254) (lf 138548129792016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 9372062969021915398174) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 134155989114996) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 1351717) (lf 92369446043676) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 738671705299648532) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p28431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4006188834c8cd319a47df807d83e601f27ffc4210bb93ff60d981e2895b16fc1ed841709593fee08d8ff29ff3072c0884ff78b1a163c0144ff587aa0c2c7da8fcd1f7f3efc3de4ff383963e223d5c7ab0fee1cdc03c4ff180a201e2258c4b10a2d3fbe14081129e970f6c2de84171e953fb60d9804501bd3fae335859a9fd301543344fe78dbe1c423f0c6df0bfd15f63fb87e10af93f9639b80749fc73dd403a4f8583e6014c03ec5b71f0901ee2f18600800301ec000807c9fc30f4c01983e69fbf178c3054fdd89363f6e17f81969fb309943004fd78c2e1b7c3294fd584c20dd27bacf750f553f4e0dc816e9fa316fc7e7c3db082e0fea7e6c1f30b72089a7e5c2a115053f162dd860a8ee307cc18082271f8a1dc27e4c28504493f1e14081189f8b1fd439a807a9f8706cc02280e68cd30f542da849d07dd184e309866882ff04f40bf4fc19e221eda7dfc7d30ef13ef6283843e9f77170434a85910c2114162ff85910ca512fe1e9859f09020f9a25ec4bd0a0a12fa7dcc47109753ede02281b31f1d3ed62da84a507dd1cf63e9873c9f670194049431d8b8a019c1fe431b86360d8418e4fb18b4e1af42ed4faf80ae026400547eb8eea1d3e3f5874e895b12b41fe4fad802200340c84fab801a064a7d4c1f3046e08947b6807887ef0f6c1fb4bd1848e2f3e20e809485fb01ac1fd42f985fa0d6417c419983322ffc1c48bce83330dfc1bc837b17a106560cc801903293e9e1978fa29f4b07e402382169f472a5c19a8a8a8cbb04fc0b346578cba160c32b4fa18a5e1122608c62b0c5a30427cfc09f01b93e7630b86549f37289c511832314493e661de83149f2f04fc0c94f95827e05b27c9c16305ed3e4604f80e08e27027c01446938da21b3c389468f8d1e162c349479990220d543d3879890170c3c40587898fe61e227c7c09f01bd3e360d381a101bd3e2e23986229f13027c0884f8783f6096c0144f7380aa3dca7c2c303044d3e0e140860a9f03006c2cd4f7f8b720fb61ea83ec9efb0f5403083ee9ef70af41ba4f7986ba0dbc13a4f6d8c1e1cd24fcc40b1ed9275e14289c493a727e44eb862913a527e6315862d13f13dde03b876b8ed63dd63fb87368efb1fac3be4f6d9eda3dc403b4f7387aa0fb403b87b58f6a3dc63fa87349e8b00647a24f6f84b20a2a65acd3505a232d2244c4890f8b1ffc3f987c49edb0f540f987710f6a089c33283ee9ed716ec2eb47fb86562ab2395c7fb0e563da63eb85669ecf0df41e547f18ffe1a84396c72d0fe10f961e983e49ecb1fd43da4f638a0614542204ba386062e8a100c1f104011b6636586d89ec301940474f5f8516182a7aec5bb0ba91e3619b87710fea1e32073c13f02d1038e071800f01cd3d6e29a84409eb3067c1d780f5038d3d5e325863b0b353d5636686610dcd1f261c486dc82e31f6c3ee87a282d7129c3e48764817706742b38485035900260b5801102e100160048005087202ea04bc1f9008616bc17582410439025604b800d01291c7e005871f0e393d4e2f4843287ff01b41ff4f51900a1f521ffc3db096a17141ff4f4f878a1be27a6c48d09d93d2e25583fc9e93169c2eb4f478396064c7a2c01f02213d0e16283749e830af418b478f9e6e1e3a786c1a11e193cfe09f81968df31b4437c47918fc61e4279ec4710a2d3cee12c82748ea31fdc3a84f39992a324c28b47b18fa61ec2087c1cb0322007c0874f378fee1daa79ac5bf1e5d3cce0a083749e5304fc02482f102d91dbe0e58f288e531ca43b740a7834e029a3e7c7e30f9d3cc605281109e1b145c1af81bc8ec33c343b043f987b60fe2797c3db07f53cb62e1828c9e57081c0144f1f9e3e1d82794c111003e0642793c5e30c0d3c960a281909e4704fc0c84f21944e074c5044f1f900e1f5278ec16102b600a278dc53509213c661ed83fe9e2f07640ef89fc9e2b11c424b4f138f5a1d263f587488ea71f8c3a947838a5e1102399c7330f053c463fb87aa8f831d6c3eb472f8e5e1f02787cebb0fad3c3640387f88f971f743e547c98e5a1f22785c7b10fa61db2784c53b088d3c1e1c78ee48f9b1eac3fb87cc9e0b096476b4f038346069c0884f018c560e1436d4eff8bc617fa3c0c7810fe61ffa77ec5c11dee1a3277dc5c10c0d3be612c828c8bbf16f42ea420984b217e410482768bbb17742bf85de9def162c2c886069deb15fc2c086069de71cc44004ef182ca1262767c3871d9d3bbe40287f89ddb3aec76e4eeb8d9a153c3734edd87063b72774c31f06d20a52773c1fb03fa0dd2772c25904f53b8e21885169dc31b3c1cd85fb0dc53b0e3658ec29dbf003c0884edd8d9614ac31586da9db73b1c1e54ed98f3e1d6e3fe875a9daf08141c982748eff1ff43bf4ed587ba0f7c28b4ed3898e11bc2454ed1829a18942494ecf8a561b72766c2bd1d9709641c983749d93067429581ac9d8f3aec3cf4a8d86622a32762c2bb061d3b0e29586da8c1f1fd43b8460d8c1a1624307411781da3ad208ac115002e045a3d2c7330f493b061e283b70e213afe09f80289d7b11c4249424f8416093a75dc7fd0ff53ad63668eb49d731e7475bc8070ec13ad62a8819f07661bb40e38eb3901e1d9e3ee8766900b201c4024eb1872609da3aec805100e1e72398c7310eb93abe0ce851f06fa06b2756c42f087d308622d84651841) (ReplayFast.packedGroup 6 0x41ee82a8ddb20d63dfc2dc87bf0ef641e614e8228a0ef112c8379060a0c710e41f2506180b6112c6e48e391fea026407c874d0e9e3c443dc83e50ae60fb282fcfa9012a046c3f5801100ca064c0df81971fae0ff401f83119bc2373404c82ff20be38ec8398059050a0c4407b8e5d0e9e16dc8314fa980ca1fac008819705fe064c0df90751fae0ff401f822b010a3ea482f844b1b8604b44b8505f9bc2373471d812720bd3ea67eb87eb010a08ac0328011032e0bfc83a83fd008200fc7d4906b20c2376a7d4cde11b9a04847d4507580ca3f5c1fe90671c9d41ce71d82331c8d417e04c8059050a417a838c44b1ca941be02d905b0f721d3c14280fea0c71dd41145061824e279a7facdc9087238e2767cff51ca939462078e508fd7019483083f90fd6024c032822b048e38dc6ee8e47024e16e402c82850896418a3f5c065012601941fc8ecf0fd6023a810c44b15851fae08d90210fd53b3e115806507f2023c08d900508b23b3a831c2250eea1d3c07d8099011e04dc6e547eb84561faa827c4cb158d3b3e6f2904f20aa38fc8318dd08fd7379472a8e3f0b721fac767906a8fd7016414282250fd603fa830cfd720ce4182836c1e109dd41ae7bf90699f7e3f32833c5710d8213ba830cfd700ca0fe40478093023604dc115906120ce2b0c2258f211bc6376c2dd86691bda379c35585a50ba9419e1fc904f1cb241962dd8e570b4a178c30385d508b61c045645061a0c2102482a8de31b9e38f42259063850a02642dc8f16a0c31164827505f81ee1fac111504f9bc2373404c8e3b050a01647d480fb027e1d3c0cb877505fe088a7ebcfd700ca0fe456190219caa112c6f2501783ae2a527ebcfd71feb100c7284fd780ca0fe472a4fc9a0aa378c71e8f018b720a147808f7e9f6b173c35786bb0c46166a7d7c3bd062d3ea66f08e3b1c0237340f9828500b200d404c80fb0e9a1d3c3ba8223044a0bfc2bc819702761c7a05fc0bf00513e9e82d85b9050a3c027aacef720853c862258de89e2f03ec3f582249e031efc3bd82249de308cc71f4e4f9de2394c2018e4e9de3103c2048e4c9d9f06fc3a9c2ff0329002e3a9800a87fb16fc1fe49f981de1c7a403c5b713f102ee28f80ba8ffb08d4810471d823e1c723fbc0531f511dc611b87708feb011482747f380c2405a087c069021d1dbe034876e8fdb014c7e4457780ba15da3f3c0611fe91f961ea8fb48fc701847d747dd87923e9a3e4c6cb0f911f6e2a58f548fa73c5c79047d18a6a3bc20d6c19d035907060cf81c0838f067c0e3420383e2080a0d7c19d035d06c60ce81b0835706740d543e187a60f821f1c3d307c507260cf81c8838b067c0e241c3833e070a114c1f30451088e0f9822287df0f541f7422583e60892374c6cd0dd11bae36686ea8dcf1b3437347bd8d963b3a3d3c6cb1e011b6e36586da8dbb1b2c36e46ed8d9a1bb23cdc6a71fad1e2e3d3878a8ebf1e9c3af44f98fba13e23cbc7dd0fb51cfe3cd873e8f2b1f4c3de47238fca1c8a30ac7f30c291d063fe87408f0b201c3c247478fc61fb23a1c7f70e8d1c6e3fa871a8c2b1f9c30a44f98fa213e21aac79706a91d063ca8354813b1d0404e47238e860272005c72300151c86390800a8e371c6c00545058dbe16ac282505d8b2217fa82dc5b900c2112c1f650598b860fda82bc065200d3f360308fcc9fd310347f442fd87b60bf27c5c6d31f153dfe0308f7e9ea70f747a94f598aa23d620a5c1a50295188e369862284c707ec131443387ba10ca0dec1a10379087e0fc821e843b07e410e421983f2086210dc1f9043517b636a85ec87fb0f6c1fe42c983fa0b2223ec3df08f9085e0fc8216839b068c0e646e38d9e1b8a761c38b1d8540de2e290369dc314ec770505580b601846ed505386d20d8c18b427f88e212da13cc27906b609fa828c0671e5d413e0d98167003e0372826c5c31e5d0c7620c83db09560c72825c5e30bf93f067e083ec9d9b0ef47665049859605b23bdc79b0ef5411e2188444853f0a7c54150438b82410a822c55b1e9d3d1e03281351e8d3b7e76f808c98130c142528c088f871f5c3fe87c2a07b0f5481e43e787a60f9a113c1f3044d410e377868a823b047403b4fd78b563f5a820c1b302cd40fe0178078a07b127c1f7503b80d63c627b8c5e30dde181a3a5c5e50a2d12ce7b8874a896312cc25844ad80da12b21fdc5bf07b60fea81cc12300e540de1ed806d096a0ff281ac53509250fee20083faa067133c57750318792078a817c1bf03251e36181878d00f940b63fa874aa057007c08c502988021752813c041012540960e581928f27201c3c98354a047173c2cd502183e6048c14280011eda088a80fc3d106991c7609e80350e3940761c982fa9f9307cc11a8fc8a037185c3455017893e405a03dc5a500f540662c8860aa02f0f5411b85b9202e3ebe1808fcc8e4f0104047472587b616fc20d83fa893301040464495892a13f424c466980c219a238ec5b900c207cc1ea8099050a3ebc39387250e3a1e6c3e987f70f7e1de43a683ef045205f407b50179f7e0fba80ac3ed01f61d3c3dc50138b02182a808c5bd0bad403e2868507096d40361198a44a0173e641de900986d20a2a803c03f026e0232802c03f026e023a801c03b090604f41f381810f521d563fa87548aef15dc2b98301044d)) (q (ReplayFast.packedGroup 6 0x378620d8ea684530174115809f00c6127c2dc83ef0f7e1dec1144ddb9b923754031803f011d376624f840907dd37462d182011e160f9a6e4c0a9025a37226e7ce831b9b091c7534dc99d26110c21c89729b8f091c74147bb86c609ea392c0670e49085e02182168f733a6c0338f348f0f010c0464753803e05b23a4c401011d112601e83e7040611fc82442cd8e6e1cd479b860f04060804112822707020b3412b83a90e821e1c1874443888613fc224469b8dde3d522bdc60f06223f3400f8fda87fb00ec3a443118b72018430782299fde089202fc05f207903fe0d982f881fb0b147c540fb84c2166a003c0ff000e03f207cc977098e25f2002c2330fc5000e00183fd000a378c20e8de4800b000c6ed83fd0d3600146f084011bca379c6f487af0d861aac6ee8ded046619a2002c41b1bc9000e1fe8003000a38f420e8e3e80b71924247400587fa001422580030d36016c7208e1080b7049c200806520ae372402d844b1c723fd401c9061037e3e5c6ff848301f20f8c2bd8fc08007001402d844b07fa10042dc905b0f721efc3a7877b0f761074093828501f603fc11483110132000c70c87531b9d000e002805b07fa100482d87bf0ef616e4142822905fe112c09387b90e9e0c4407f869b0006371c34b844b203e384a001c00500b60ff4200905b0f7e1dec2dc82850452112c09387b90e9e03fc0018dc782fa2b82001c00500b60ff4200905b0f7e1dec2dc82850896049c3dc874f01f6026400183110f761edc7888e131c2a371c25f81371c3a1af44f947bb87fa1004002905b0f7e1dec3dc874f0b72016c2258127050a03ec07f82290622026470d8dd10ea705f409b897886231d4c07f400587fa001471d841b1c7d001634d83fd0f7639540028697062239643d78e5693bb02f478983e486230ff4726812708021d346e6813712e900161fe869b0f76395420e8e53024e2774002808100ca3c82002c7bb1cb23954726841d1ca60a1402c81f30802401c6e683111c2e37647008041000a391c83940058802376470080991cb2049c22d80049c8f395c4ecc6c30f5d001621c8039080229340028e5b1c9d0c466e68439007202641e981270622380424183e30f5240b438d89d901ed0c467cb813f037e0c440cb49dd87fa1a6c3dd8e551c9a1074729812708021d346e6813720ae385c4ee89f31c8e27ba3a6c285024e01643a647bb8836019c3dd474d813200e421c80fb0e9a3c443a183e5017a15cc1548f16a043158c0f34fa79dea3daa3a9c1bf0ea608a23d7c5bb0f5b16942eb474989060f8a26dc6b50a09001601c83d30f521eb43d7871b0e921f3c26d813b000a11fc0d481689e43385c4ee897912fa391e3588e4e93bb385c723830113ba1aac4be4e5b897e0f9472d859d0d523daa4eec31b1c9e277272ec3c106e93916032808c9c83127c5704deb80ca3e5a6efc5c31e31375e176848e81f30f4c0908099087203e46eb4dd98076026421c83d3027a120c38d8dd78f520f8a07cd02d0e3603e44ecc13b205d1a6e1fe84010456022c04190210ba6107420d85cb048e375c6ec8e371c7a1a6c34c8e431c8a27647204dd99bb237746f18de10d361a646f58ded0c2e27643488f212101376602c8dd91f4e394a6ecc127050a4034723869b0d32396c72e8ef113b21bcc72c82931389375e6eb8ddb1c76049c22589f29baf41bc6ee8de31bc2375c6ec849f15ed375e6f186691bda375c17f906b1e423dc46f34dd79bbe378c0cb8691027e185c8328dd6a0df049c4be5065892a120c577502187fa020c2008de5045638fc80687bb1ca9403602c8fa69f63132c4bc4e5d80b23e9c72e4ecf86d23e62730c30509422a9a4ecc6170d4e410a3f5c52f087d1eee78c85c31cc11d1e3538e448c2705740a543fd87fa1fac8378fd713b237646ed8de121063c842dd9021201a3ec46f586131d9e378a309c5b900ba127c1f787bb0e8e177434b86b11bda0c2c309500d9bb640346ee50219fae37846ed85b91bb2017411582471bba1f8c3bc879507de127c83e49d987fa40844ec4bb18b3e0f9a4ecc3fd20de3f5c832906f1fae1fac1fe89d9176241cc7e4c6c30bb92766115824713b2112c7098ac7093e419c7e449d9848e3f5c70b8e3b13b2049c142907b20cb419472c507b80ae08ac1238e470602088c3ba874f01f6026409b8dcca0df41bc6f25071844e3efc1f7506f87fa1fac82f908520e2386c04a811b1caa38fc563805720f6416c83787bf02fa1dec1428228a10b417c1fe87eb20e2049c70d822b1caa2b1c71f906b02fa41ba841c3fd1585420617f906aa0ff0a141124ecf8d8e1772390c72101f50ff6767906707f93b3e82f8ecea0f716e472a4f17850a3c5a780c5bd0d62176a4ecce471c2e38ec1808127050a276480589c09c27016c7098e1104663c0280dc2bf02953bc62de86a9203539267788e48a0f315cc1f247218e9e1c8283bc4911ca314342204e4f893e128472e43fd9c9e019c1fe8e511cbd41d604c871e9cb3112c72c505f80ce0fe27ebc06707f93ea62af81cc9dd310c40534ce799ca339c28b4e1f877a3ba26e1c3010606387a3f5c0650fd60044015803f1fae41d40c98197037e0bfc7d480950236417c83b8dc31bbe10e482a8ddb20f616e479085bb148a08cc6ee8fb11bd6167c1f287a90c1e41e283ed0671bc5) (ReplayFast.packedGroup 6 0x25c6e089dd1c1e00bc0bf8e710b720cdc74187770fee0a04526801f0f2129360bf8e710b72025c6e0805313ba383c01787f500f21cd47b283ef0936183c7e682ff0eee0cdc0e5819a890f121c5d849dd9d4e0cdc73880491c9a1ddc09f85b9012e370402987f502fe072c8128f2309360bfc83847918396046219bc3371d4d1dde7388e330fea3a0c18d89dc866f3aa40bf8e7100d63a6c0348e33001a1fd42d4821d0596293474187e306021ddc3c883370d2e3daa526c5a91d523dac0bf806900d61fd43638a4c82ff025c6e08e7102fe37cc1188fc1009239926f9cfef012e37046f9804f1d2600cc7e980770e6a183c738907f1e423fbc04b8dc11be6013c74980331fa601dc39b8f371e2205fc2b983e71d4e11fc7b08e6504060b2c004803703663752790cfef012e37046f9804f1d2600cc7e980770e6e3c440bf8ff31e4215cc1f383e508fe3f0c21c8dd49e433fbc04b8dc11be6013c74980331fa601dc39a860f20fe39c205fc0451e4205bc77380be9fe73a0c7f780971b8237cc0278e711c660c043fe4fd39fa637ca7f7ce93012e10446e04fdd81ee3f6e0ba871e9fa7025c0918dc09f8305fc73880971b8208c411b8e651d0639347534f9f8b1640624fcc02f082637923a8c047043505fe70780971b821d447418e71046e00bc6f9804f024a01cc39a860f20fe37cc04b8dc1009e39c4707802f0ea23a0c11b812500e605fc71987371e2215cc2dc8e9b1d4e12b475184151f3d05fe39a87550c1e1cdc0f98de1060204f42bc822313f205fa3a8ce0f1d4e39c404b8dc10ea23994118802f1be6013c81c8e71012e37043a88e6504623aa42dd802f1be6013c39b87351e22183c091907f1c7615cc2dc8eab1d36169c35e8fd31d4640a47e04fd39d5216ec20b85d49f83025c6e0802f1f3d1d466f98e71012e37040918235048616a4017804f00e61cdc39a8f110c1e41fc2b985790b723a6c6e68ea30ea204f4719806d1e6a10047cfcde51d251d463a880971b8200bc73881f31be6013c38f80991baa011c10e82cb05d6055c2428eaa9c7708ec2d082d71c753d860248e4c8f6f37543db80368893011474985a3089129367518e9b097a38cc24f8a4c9ea71af47b5461b8c360b22790c0451fa5391e04b8e471b8138ee1018e3b0ed93c5e02485af05e20872789c0a11ea517ae2f582629cb716442c08658823b00b4027811c9cb304a40004e57886a0f9272ac1331fe5394e04b812f1b81393e0d981331f3d393612185a905d20872723c0331d25385e1698e169c83169c35a85d49c7b1b9438b4e3b8e7a01ca71cc06d1e69386e21a8e198b460f9270bc5a1040538562d190629c031af475545ed885e17b23d9c2bd06311cfe3d487b306221cfc08d80768f1f1e3c19b4dd1880237426e7c0771eda08926e6c5bf0d8e105c2ed4dc99e6a105c21c83fd1d452f3e3dc83ec936b101c74947f5812e370411a8e708f731ed403a474d826e0252394c5b91ce1025e3a680970e523a0c753813717a11d363948e831b9a375409687b91c663a4c1e9803908721fd44da8df30132015c5e780671d3639c4201844b0e992f3e3dc8e331baa409c0498e0f008604f473281f104d627be38d87458e8a02f24dac13501291fd63fa80968f73025c3dc87f5883a3a9a3dccdd50f723a4c7d980431cca09e46e4826b0872110c5c347b99b9e1ca604b8ea7083a1ca43dc8dd5025a27bc12287f51cca09e4719826b095a26dc74d84031d251fd60b987b91baa04b43948ea70642091473282791ce20c6c135830113691ee639480971d4e107401f8f611c663a4c75389ef048a399401e85a30e5239c470087b91bc21dcc79b82011bce080c1328e0f05961fd24f7c729179d27761808a408e5339c44f7811b1c02025c753841d0f7227743944e1388064032394c0591e2e02643944e01846639c25e7c097179e3a9a6f6c0630262027c1884de98262023a3dccea71ce2025c20e85b90f7100de01b826b0401379e01d82d10405378602e8301044d025e04b8ea69bb70e4c77240978e4a025a3a4c0d30885025e75387491cca09142d480971d52371e2dd85d8845316a410d40979d3608a404584010e923994021841f0b5239c410e80971d0608cc80689ee812f3a4c11484010e923994751809705d23aac707859f007637943d48f6520b627be09a8df293bb112c3dc47499d2600f42d1822902363a8c09a81371be63754207826b087202644ee4729826e37522bdc03d0b46379416887b30e52080a114cea3045227bc74d8ddb1bc239942bd802b008200fc7498e0f1baa1014241826b1ba115ee11480650e923a8c11489ef1d363784732857b0f6f168c749457b9d4e39946ed80650af61edc749813f007a383c6f287b30e52080c1688dc7011915ee73282cb0af5379624183e68af7376c0328e711d2601842dc900d007a37cc101857b0ed11ede6ed80651bca1dcc3db8e7100c216e47e68fdd07dd37967888e93007a0f9c23f848302da383a6f1c29b044937866f08ea68af73d942bd849b07dd37860218229048a39126edc22b1b9239940218e449b9308b473849ef845201946f08f351d4d08a66e48dd5007e08a474d80671d4e106c047422984523a8c1f484bd1c66127c6f9844b024e27ba114cdc91baa00fc031808d1b9237547198ea31bb639c420082291d36))) (q (q (ReplayFast.packedGroup 6 0x3c7c2b340af870e02bc0d74e4d8d963932729cf130a2d07261d981c885270d6c1ab87f4851f0a4c1b1828e9c9b13e436e4e47a0a60a32253c661094d38ce75d857c9c1f11e40a54e018766154c3764777829a1dda0d8c387036218bc6cac75f100636526f9c5270db91e66366866305761e643754de78c3a11f239dc61f0e751fc63f88ec283933acc0e44de38b5a08623c0c78105b137561ad835706b20a346e4c6ef062d370615d832705b10d562a283549b2b149c36d4d93900a2ec23e4c5270f91129e23784c7094d1f2e2a587ca9b1f0e9c3754bb18a9e1bb2526c3850c5e1b6a060c0cb018127762a883b30dd926d610282f28183030401447c7840a09223c4c507088913e627c88008e671ccc3e347658aa610b2313c3850c4e1b6a187c3ab0a9a05f433281c9061e1e243b247f7900a1bb23fac10705151f8e3af87c68f9f3aec36d47cb8cc21baa3dbc55101ea07223dac2750b5a08723d5c38b0f2314ac36e478f840a0bd23bbc62505ed1dae0a682f88eab034c13d473f80da3c8a394c3b30dd61c8e75981c68e2717141fb46278f020b6a30cc8091d761e9a30ac36904ed178629186290db516862a7842c8afb18a476145219dde1b6a251c3b70521112633386ea885b0eb41aac6630dd506c61c08521017205540d843098f96203a183c5c520a10b363ff872d0d4909a6219851684cf05cc32f831883e301b41fc41bb80a610342dc80790f6a0fba01bc5a3006d027611c809c837325d44b480f512c5066e021821a82ff106c7eb416f9c2e0b4c3c74113809e40e205fcde70ed6000204ec03d1c2e3c2c25f4097808a05bc0d081bb0a2d00be754817f013a0cdc74d872903723fbc0178e471d5205fc04e83371d36044c3fa80e9012e37046c78d93017e38cc2bb8e7100f207c41ea87370e6a3cdc3078f6504023f341f683ef04d2099c184830702f20d5438f842d0e4502fe0cd87371e6e3c4405f8e0f027e06e47f7802f1c8e044c3fa80971b8215dc2248dd483373fbc7238618817f00bc7238ea902fe027419b8e9b02261fd404b8dc11b1e364c7f780bf1ce216e40cd81b9059a01e20dcc0bf1d0600bc04e8ea91d4e16ec2ce85a11c0217520cdcea902fe027419b8e9b1d4e02fc7418e710b723fbc72381130b761fd404b8dc100f21cd43078f650336017c3058ea30b021b1c2ea40bf9fde02fa017cea902fe027419b8e9b012e37044da8ea7005e39941218e83017f025c6e08ea902fe027419b8e9b1ce216e472381130fea06e43fb87350502183c7b280be862301a475f419b82261fd41408e71027716e411240bf8fc63f341f7813b1c65027604b8dc11d2600cc1e98ea7005e10040898ea90b761fd40bf80e91b1e364c05f8e9b033601a47388e3303e616e438987370e6a3c4479b860f1eca00147e682251efe0fbc7418179060e0a0414184a304861c7c3058e65085a17842d1857d1c2a0f9c10186270c2a02720cdce93017e3a6c04b8dc10066100408987f502fe066c73285a30aee375404f87130e6a04cc3fa831102fd1c4e2008619822606e22bbc03702523dda188c3111ce1066e74980bf1d36025c6e080331d4e00bc20081130fea05fc12181b91ce23a0c39a85b90c1e3d946f08225044e0fbc719828102770bfc24d819a817f025c6e080331d4e10040898ea90b7605fc1ed806b082e02fc78c8ea30e6e1cd424d8f111e6e183c3aa84bf1d561864732813b1c6615dc6ea84391b920f8c707847f1e5115de73881f9012e370401981130fea05fc023809f005204fc0c28e0f023237941408573044904ee753802f04863a0c73881f9012e370401983d302261fd40bf85770602400c1f281811c1e10e409d80490e26375230cc0971b8200cc7518401097e3aac753802f0ba617443fa817f1d52168c70a82031bca0f9c6ea82cb1c1e11fc04f8659008a166430c8ef70052156c09f84ba8227025c0898dc0817f1fd404b8dc100ee02fc39f473b82820b220cdc1cb00d240ac0cd428980d240920dcc7f5012e01e46e040e18286059a05fc17f00d6025c6e080bf1c660384089c0531ce103863fa817f012e37047fd8076817f1fd404b8ff11b8100be7f780971b8239c402987f5005e39940188e5300ee1cdc79b87b7017e05fc39d806b013e04cc08940bf9fde025c6e08ea902fe39c402987f5005e39940188e5300ee1cd430787371e6e3c4439d833700d60f6c6ca8d9105020a2414382251d4e15cc01b84170402080c6ea8ea31d260994165809f13f20f941f38e0f086a11fc02280e501c206e479980be8e7f04a46ea473b812e37040978e9b0e7639c42dc8fef012e37040178e650062014c3fa80770e6e1cd479b860f1bc6080226cc5a709b11cee0178e651d4e3aa42ce85a11d5613662dd86b50bad0cde035904c805f3aa401784011d4e16ec2d485d8805f0cdc04b8dc11d5239c4029873f1d3641340178e0f1e2e3aac75387f5012e370420b8e931d4600cc3d584be805f0cdc39f8e9b1d52170c78c849b209a025c6e08e7100a61fd40178e931d4e105c751807909061cec3e784d90d2e16a42eb473f9ce2025c6e089dd1c1e00bc3bb873f05d63aac3c880971b8200bc02987f50f551cfe3bb80971b822774707802f1d4e16a419b817f1ce2014c3fa821d001e3a4c5268eab0e7e121a526cf531d511e462438e928eef) (ReplayFast.packedGroup 6 0x86628a8503088200bc03980ab0b4a2ebc4d38421027239645dd845b0bae13a45df414f80aa00b40a782190aee27647bf83ed20f234024ecc44b13b222fe28a836f0a160d942818511034e068c146902a8aef01547f1421980aa00b410c823519f908660d381a51a3607e40d08077170e2c6c45f873700523c44024821107c632940aa8b9e829f0154115824319fa416c2dc8dcf190901d6016812f005e01cc05585a50a2a140c132826b00ea1cdc39a8f111eca15dc48f844100f6053c11582431a3e015459c414f9a96053c69784870432365a48fc5150a16140c2888ce700aa3fec600457780ea1cdc097802f00e602ac11f85771672247a637cf6300f5300666c905b0b72373c6404b399e22099401685150a16140c288844100f6352c1f285731ee6112c79c8dcf1a25247e13285150a06110403d8d5e8aef01cc81c407580e640e4016812f00e9053e67a8d2f1ec232ca055c515034a068428181a718e2313c6ac802d025e102c1ea805518de15dc1358ced03f211042118d431672247c49080ab005201246568fe51e221c7c0a783e28aef31c46278d59025e31bc02a840b005a14540d281a10a06069c2bb8ced03f211042118d4316722f644908029009208446568c0102aa01d47ba83e28aef31bc02a840b005a08ec03b85770e6e15cc3a180bd191a373c6864c6f8872350a5dec4111c2a41ea35ecf630c0118d620a84111a7d01ce31a8073185e40642df802f0b4a0f6c28a81a50a0614440d386bd0bc631bc0fc80290882310c0248fcf0c0210e46198417040e312c2488bbc98df00bc80c86bd0bc6169428a836f06ba140c13a84410c011af60398c568c6b01cc61d90190b7e00bc1ed822b04663fec61f81f918ae0ff62d2836b0a22178c3d7859b0d7a1ac43114073805e40642d285150a0614441fe822b046a08fc7fd8c6719fa3d846e684411a0212446508d09087201ca1fec12f203216fc01785a507b614541b781a506ba140c0d383fd18ce014c8458441210231ac03b87371e2231e42f18fcf0c0217f420b827518de07e425f80290b3631ec10386350f5d422e1fe841118d50ff680c83fb07f942262088d4a9f9f00bc2d2836f034a0d740d385e30c02176413a820703f200a21fec12f203216fc01785a507b614541b781a506ba140c1b58511034e11041fe85e30c0217f413a81f90052166c10387af0c6a1aac31143fd805a0f6c0d281a7210e07e401480491f9e014c03b87371e22352c659843907fa3f446b84fcfa10e069c0d283db03f200a402485bf1a02328421c80010e6e3c441fe8fcf1a11421e01690871a02336401b8e159e163852843c02d00a601dc39b8f3719ea00dc6a550859a02336421c826b17b140666388c4f1a1a350c0298235025200b421c841100ee1cdc39a8f110c1e0f942b987ed044a406464650839e96361a840c02d006631aa83ec6c30bad41ee11d8036a0e7183c3f68c8ca0e316ec303506f8b76361a6c5c36f06ca069c0d18d8a9fb310d47ec501985024062832ca47015a27fa814c5c11ee13fde02a83ee9acb06940d0804902d1358e7b88c5c8f3735943cd8d629baf06940d085030a2205a46eb81669fe7084413a4fc78ae20f440f34079846e01e27a5c1a5034e3fda72cc36f06ca069c0d185bb1b170a3408c4bbd89062ef26c3c6c10ba92e6e2f185d51f6a1762569c303173501ce2418ad2805f3fcc1ae836f04f614542818c75088e351c0178c53008640a40398d870bb7021c09685da9b0f357421c840317b101ce1ae836f04f63fcc6a3802f18a6010c81485030a2a111c63a8d8700e6324408f904d010e176e21c89b880e7069c0d18337010e0442017cff31a8e31d4015807319e201246bb8d4700a200bc20084071e6a3572028c2351a2100be6a3807319e232c402887370e6a3c4430784871b1641940178d5d1a22069c0d185b90fda3f1a017c5a90b7e396435d84171e96176c01782431a2201f46954e599962351c6b6843907f901460948e5900a201dc6b68cd100aa12b46ae4073825208ec01b876d0e7a35dc0398d5d00aa101c03b506580a63442039c23b006e1db43d883fb1c29014602880729cb3105472c40bd8132047c05e5061846a319a824c05518ce08d42dc8dcea07b101c6a1503980aa014c682502f881610546aa4e718a8e39c2815c1191e7140a663a826b19e1409680f82851a25407e28a850b0a06144479c5019834e068c08c4f5f86de0d947af4dcf834e068c08c8f030502046c6e748d5874a0f2a469c1a5034e234c46a8028a00704d47814ffb9ff608b411d8c3a9ff7336411a8c369feb33b41168d0c9fe706940d38ff30052351c1ae836f04f607e46788c7504d6145428184470872234a7f9c35d06de09ec6888c75034e068c1ed8d471aba00e42dc80611fea33c413585a3045a08047f987689feb34441ed8d5d00c216e46a380390b0a069c0d1821b045635dc1228c530252101c03b87351fe7183c83f8fc7844a3f1c648421985d608627f8c0b9035d3fbe1ef83db09713f5e2d5848e9fa71b542f485169f8307ec1454f53830a062c0144f29897a130423884f09e43097c1484f1387ba10fa75fc63d0c9a166a755c54506aa3aa67a885669d4f162c2bf86589d4710a421085bf1e310d561d683549d370fc420f4e9381ae06f2741c50d0a0e12ea738c1c71ccb)) (q (ReplayFast.packedGroup 6 0x4844eb417580c6314c688811d1aba16e402680ad005e31d40d1812f046a000439a860f044a0a04096c133022904ae08e8d5d015a344403480651922314c11a900c82430dbc1b280e908960a14037828b01022fba08ec04d015a3444033806b00da314c6488cd1024a351c0198285046a01dc6bb87350b5216fc3078225044616dc1808d911a561ac412185d6815b048408e8067015904760178c75008e07e40d281a700520f6c056cd4708063572017c5791a2205d46298235095a05d4629812b023a32440548d77005e00b402980770e6a3d94307873703e6145428180a9088a06840d1806b00d23574668812d07aa16e47e683ef048605f40bc8b59161202b438f44ad99e212b46a3457982ea04860908c52895b05d4629802d177905d608e8c910152226208ec0a9023a314c0ba844b1aba019c01741759a2203a428a8503015211141b7835d03420d9413d828b050a2c9c5f980b9179904766888235023a04862088d46823b0264090804f1a2212b4668802d023a1cd41428174895b3444016804f00a212b408e87370e6a3c44475860f044e0bfc2bc48eb8ae6418c6a344ad881610546ae8d77095a35b22bcc7351eca06940d1905b1aba01b40c8417583e640b43078225044603dc2bc81750e35234e14289c2917f154c0e3489980c600ba417c38b0db91fce75c83ca8f73407c2258d5e83d306840d181e88efb3564225844f14f51dc60d081a303c5176e11a8d0c85730dbc1b28291204a267a0a7c235047e33f2096cd1119a2357469585b908161dc2002cc5318ae313c0398c3b000a08ac1198743187d001662785bb0b4a01cc2ed8c3100d230d461d806b188e02ac00287430486053c20087e71ac500162f185bb0b4a01a461a8c3b06ca0dac61f83150602182c08389a1049204b4132820500d230d40358c47187630fc00287750efa0c041b58365062a06840d18281020e0ae430389cd07920cc44ef870103d104b600e801b0bc6166c006836b0a2217fc096821e8e87006c00e85bb07f91ce62d2801b003a0dac28885bb1735055e1858be68017002c0ab45db98a6176c6238c4f0b7e0d94074836f05163f7c62b46bd8b863f7a2edc0e901560dbc1b28c3b05160a1409c844b138904b675f8f710c4502ae055812d025e30ba2dac40d0fe506ee24f81ba815701cc0318127025a318201bc03d0b4602ac01b45779a8635642028d6881573c2c1f24073815601ca274c5150a16140c2888c6d04d6339a039c36f005e0d941458073204a01d4227cc8d050a34321f6ccd9050a320203ac5e31f8901ce2ed836506de0a2c1ae83ed04ea068403988c9113202e47b188ea80e7176c096836506de0a2c274835d07da09d40398515034a140c0d384410aee01d42008029089e3fd42da826b19d916d64d980851701113e28a850b0a0614442278f350b6915de2ed812d06ca0dbc14584e906ba0fb413a80730a2a06940d0850b0a0614440d3844100ea00a42bb8ff50d7a106c2dac5b51a091af67fa85150a16140c2888f35210a16d61168ce68aef15dc2da80851725176e1b2836f051613a41f6807318da319c6308c65045a049c14283db034a069c2278f4b00523cbc45c808b1045113e28a85030882176c4e189c5133e113c04489c08bb7021c0428b971726113c5ca44e987da01cc1b781a506ca069c27480ab0516176c6338c6118ca08b4093844b050a2e5c47789c5010a00a22edc36506de02ac145851509d20d741f6827500e6140c39c84410d7a10e43a187b904d6176c5ec47b9825a336482a8c810b72112c04c828520291d0e0d281a70052234c498826b0896320239cc4030d7b33846448d0104d6112c1428bcc8b6b27944c480b9136d15de04480871306269c05c899c89d3164c1ae836f07da09d401785850d790fb6039802f0a2a0dbc0d283650a06069c0fc804308823d2c014807501560a2c1f684e91fbe4092274c8ed11e210e42258c8887db319c630821988960a1447840aba00601ca03ac3db00e631b469d812d087220bc09a83db1a0a0dbc1b2828b19160a14476407380ea08648408453043201cc0558c6d081604bc01783ed0b6616d463c8f7118f90fb602a8bce815701cc0558075087210d401785a506de06941ae81a708ca352c2f185bb00f6181c2fe82750df61bf40fc87af128a3caa10cc075185e10e46214075805e01cc05585150a0601d410c8c370882315c2dd81f90b4a0fb42f186070bfa0dac288845b0dbe3dc437e8623126e166a1f6c07b188e069c0d28c43080607e460a8933084200a410386c10f5d08661ae836f03fe09d403a802f00e602ac6378c56829f17542ec86c3049102f62d2906e80eb00bc03980ab0b4a01d4200840b205e41bc6af4075825e01cc03a8c6d20c201548408c6b00ee1cdc78883e50ae63dcc225904918c101d603980ab005e14541b7835d0a0600b403a81ff177a09d4220807b1a9501d6016812f00e6145428585030a2201d467380550f72247a03ac075005a04bc0178073015614542818441029e086411582431a0a347c02980770e6e1ce43a1877d017a0fb210cca47046a34120a7c02d025e01543dc80550a2a140c2208075005a04bc03980ab005e053c11f80770e6e1ce43a1877d017a08641f6c1f9034a069c45f85e30b7601ec3058207040a0a0401488f90572248419885d31275) (ReplayFast.packedGroup 6 0x178c02a8091015601dc39a8f650c1e182c3038281027632f43f286ef1a2d0fbe2dd85e31ebd07ce04c8fdc82f3015404880ab00ee1cd430780bf07f6015405580770e6a3d9403985b707de01a4307873707aa14540d085031a2631e466981f31f9a37840bc8d2f0882421c38f824320c916de2dc8d1287f7344c812813a8433006c00e85a50bc616ec2cd85d50c0e0dac288866b1c82188a101c3e51e160802090c435024104960998f888003000400680730026005401780bf0b4a08646894001800200340398013002a00bc05f85a50122049410182198bc616ec2cd82191ee2176a101c02b001a362c6498053024601dc39a8f6520b6357a092c411081634ea000c00d00e602fc0008fd100a616fc02380450056004c0068015005e169404886350406049464e812f00ee04ac39b82651e22386421a807b1965049631a8053008e00ac048802f207e1cdc39a8f110c1e04bc09289f907ca33a46b884350256099403d4125808e024401785730b46089467a828102490ba611285b71b35049600980150b4a178c2cd8125043317f406c85fe840718d40298091005e32a4670812f207e38ec39a8d4b1a9e183c2f1859b0c2e35442db87ed1b9e322208ec96b02aa2582000c11d017e00340398047008a00ac0488d01194233642d1812f00021cdc7888de51fa2342208ec00d07f602fe05f84111a8502fe0488d43006634341018d59017e003435885b900a601dc08e90730e6902fe6868053017e350c0198071012200bc097821900ee33b439b85ad01c609cc10f8f1104a20ba41758cad090e35fa101cd0d00a602fc6a18033012200bc0d081a704060034035812f0432323403b8ced0e6e1cd41398f110c1e039483f843520f1080e1ed80bf034a069c1018ced03f2011c0144203817e343404880531a8600cc35880770e6e3cdc7888071034207fc2d18219049a0f9c1018045195a05544ff46b18236048c7818c8c8433350c2d18033012206840d3812f00ee04ac39b82651e22395c07241758266068c7c4412184ca039208ec053001a00ac6e740bf9af604740908175005e178c0398069023a013405580911ab231c46868ccd005a16e43f380771b061cd405f821882eb04740ba8d58824b04942edc36b0a221b7c311417580e60134055809118e23234016903d00ee1cd43078d0d0b721fb20a7c281024b178c3778608824340f46ac411d86ca01cc035836f051600bc35e8d7a812300bc08e85db023a0244627411d845604740718091000a053c0ba8121024a08ac04882378b7e3ffa092c11d0456038c04880050d86053a090c22b022a08ac08e80e30122053c00240e3808e038a08ec0911ff504562d2907c8227313c69382371a19038e2d6827304350246115809100ca415c03940918d620244092822b01c61074813809500c6019c39c8113190a33f468f8d1b08060482071c041024a08ac0718093012a018c03387431a46321467e8d1f08120482071c1a1034a01040b38169024a08ac28185110836123c07186490f5e045404082f0822b142c1b78365051a144425c81a3022a000c11c871c81231ac4092822b0af2024420e8093012a018c0338739026e047238ec22d19f904760898ca5190a33f468f8c691a36100c38e8cc0822708cc68940918af2049411581130122106c47582330239024611581250af2044c28585110e8602440318067097223ac1198d091a0a127c2d2822b06de0d94145823919b2086c13980ab053a271a3a1c50b0a2204dc039806709721df444c874311d708cc65e4899846634223bec2331a091d0e24f8409158d044e0898cc11a460dbc28583650a2233f43a18137026a0a2c0398c85050a019c25c8d1f093e29fa089cd23194a330428585030a22106c2488d1b0972044c68f47439982348c28585110122019c25c8d1f093e348c65285030a22124468d8483080a3062358c1251a4e08cc6864125845604943588065199a1d0c66946b18456401c0394125824a15e6006803f00e512b60d281a70b2616540144125824a05cc115850b06ca0dac28884ad00c6019c7fa85a50af210745e886c71e020c7c260906d069915e60b9850b0a2212e46eb811d045a000a256c22b011a0bc609b8072824b08ac2d68125043508662e0860a824b09cc039806306ca0dbc14580ab045604943a18fc9204a02044b4412580e6019c031836506de0a2c3be8c8c823b144428184910a1605cc25c8d091a0a34046508113893e120c57540e3834a06841788166817f0a043078224815b08d4142830102263db41114051808a0372017c0ad19e2351c2d1803d0a06145421f811d192200bc63a81a1034e038c08d812518a61044027805100ee04ac39b82651e2203940228cb1017e27e46958d6d02eb06840d18fc6824b0dbc1ae81a1034e00fc13b80e481c7140c28a843f1a8e047464880ad19e200bc63a80e31f1a099401f8c53024a1044027812b04623442095c5a3007a3ddc100411d815a00bc63a836f06ba09dc09980e38a2a0684281843f01c502b60178c750a2a069428181a703f2011c68880ad023a00a46a3843f07b63e346ae80610b7204ac0988c53006608d46e7412b805e31d40d38047034a04740fc802907b63574688836f06ca32441458218823b04740958cd0823b04746ae80ad1a220dbc1b2817302ea3244225828b024e)))) (q (q (q (ReplayFast.packedGroup 6 0x121e33786790b35113e12c827680ab16e402a407980a601e2224c0530ff910761d886ec8837154c39443fd87261e3a1f7c4d5209d0fb602c907e87d70e1c1f543d38aa60f4a178c3ad05e1049e1c581268277018409d42e58a46293201dc03b090d01c6172807087d714a47f843e982c206f21f3c7f907cb201470043d387661baa1aec38b0a561d6c75d81ad0eee3b0a178c54b08910ba62a98eb7100a071418286ea815b14a405642b98a8a159a10cc5410a3e159a0b5c16b0389080e1b1835704ed002e04c8035001507ce2b38f510dd505e61de828a82eb0da41ac820504ed053e1c98347040a18543c7412d86fe1782093c52b035d02fe2b181ea815b02c40d740ab8ce23faa048c3c71f5101ee0998fb680e3050430d405f80ca3cfa02ac05f1f7e3782017cda5046a37ba016c5e3000b170c3034001800201c40168c4700aa00bc1b2800506de0a2c0968c56805b01c40008005186200b462580910812403461d405580e20152002c00100e200140358c47005a312c0348c35187616e40268091005e10246ec87e718ae1efc62e877b0b82053c09d4005800201c40ba800480e301c403d82f100ce00b404bc0971aaa103c69d40978806102469f407b80e20244178808100fe2912038c09700e6068c7c4809700e615e401781f300e210047c681a703420374132843501220dbc0d28365051601ec05583ed1046209c01440ab812201c42008579012e01cc7c68435034e068406e8265024e048420d8d4280f702b4090807a812f01c42008579005a0244017850b0a22019c041806300ca12e44b280ab03e6049c0014071805a025c03980ab00e2019c2bb897080e3025c03980670a161444016806509720d941b78063051602ac048802f043240940388245133d01c6039806700c60d941b7828b0156409403889c1138e27141f584e8812f15e4016802f0a1614440f980971e96019c03180650972000c09385770b7602fa093c1a7034203741328f8d086a02440908178812f15e404b808e8243168c09040978af23e3401781a7034203742f9806700c63d7c05f402d812e00b40338419040502f606985fc812f00b40008097082e313a04bc001005e313c05e8c56805b00b46ac8001189e025c048836f06ca080c0318c8d0516113c093844b172e01fc4e24203a00a01ca04bc02d0122100404b8d591a1a080c80690031919080e0318d0d201a32320f9c1a1034e09cc06e41799a7634048068c88824300f41014097805a01560008c4e805b0004016841d1886311c200802f0b4a024461d8c570bc616ec7af80970d8e175c1218c37007a04843b487a900aa3f6470c41218b7201843078f830449025e2dd802f0bc6000420e8c43000a100404881a1034e048404b8273008e04cc06e4121800a169435d85d7049209cc3f04097987e30dc01e85a306e614540d2835d0a160dac28882f518b6385c3b687b107ce121c23f8097186500b601780bd005901c6055836f06ba26cc4cf824504e900b6016807100c602fe04885150a16140c2888d131a96357c7098f38815b049c644407b824e3202038c00118ad015601e85a3040100b60008073005a00fc62b402d805e16948414001805e02fc000802d205e100405e8054805b000420080bf00e200bc1b783650b7e01ec03980ab009a01b4035828b025a04e41fb802d082a35c2016d0251a262084412809106ca0dac255831f137a0ba43b987750e9e145428585030a2231e479c8cd3005a07ca03dc07b00d605d203dc02f017e0dbc1b2828b025a0156844800180aa02b4097807b000200bc05f80910342069c68280530242038c1398d3b048603940198d1f086a01dc39b87351e22183c1f183e500fa11fc2cf879a824302b402a8d0500a604bc03d80010122339469d803100ee1cdc78881a1034e04ac0908e18815b01ec0bc8175015a014c0278c82815b0d941ed800106de0a2c0d381a502f200a40fc84ad00f602fc2df80910c1602b20bcc07b017e00bc000809106de06841b281a7009a01ac097828b025a4094056827301ca10d46a5803300ee1cdc39a8f110c1e0f8c0bc847f09b505e601983e50ae6167c1128d14825b16fc7ef40ad825e06840d38cf51a9600c4095807704ca1cdc0728f111c3501ee01780bf012202ac7b1812d015a3de403d908718f104b602a80731ec6006c00e802f017e16946af85e30b7605e2056c09100e602ac7b1804d017e01c41b783650b7e01b4035828b0272420403b8737057204b46338c6318c202b4634412d86d60d9418a81a3025a340465e8c8307a610e404c882d132a3f6c4ed412d87de04b466283e918fd0ae6039801b003a02ac048802f04860ff415c43ef9a3632141f4c43911a504b61b2836b06420c040568315191210e44ed405580aa420402a8031006604b467041798c0e17f41f7859a825b00bc0008055006602440d081a704e60374680900d0266322202ac05502f202441b7836503460a3409685b707d204bc3dc8f7280ab05e401780bf0b4a02442f185bb0bb617fc13282730c6a00bc2dd85e30c160a04048812f00aa01dc09587351a02183c09d463580aa04bc03b87350c1e182c140813b19b1176e05f85bb005e178c0bc836f06ca182c145802f000204cc0d081a701be17ec06e43fb803a3e021f7c6ef0bb505e6039802f017e05e41f780690b76) (ReplayFast.packedGroup 6 0x32060d9875085d30eb4174875898ff154c1d981c498fb0e5c32785370dc522fe1d988be98f7059478d4c7998b6010c17944d395fa2bb42698ac898eb162c2eb49e593ca2aea638c25f018e3ba23b5c6250ed531be2d485a705f110b61d3854f07961d742164c6d81d20a3a635c4df08e23c6a634c1891f31319e2d585fe98cb085417c49b393661bb2631c1fb051931867cc8069051d31762ad86f88e4738041d985530e45316e1798c350435315e2d685fe98a71b547ea4c4f88e2137c625c535091d311e2c485fe988706240c1802881ff0abc07f47758da61dd261fc045008e0be22f5c5351e79028e05185ea8e871d0c047415f8a7a0e540af4c3b88f2145a61bc5d3011d30ce324853918651d4661a875105e5099e2a983b31d6e20141334c3585e616bc17b48ed877e0c5a2bcc2bd0af112ae0b188ed05f20b042554c3382c630ba374c2f50b5a1ff21d4c3a9100a1ba2618c15d05ed30be2708ebc983315740e64c159d8e3b0a600c535087d03fe07f8a6897e715740c681cc97cf1cc44074bd98abe3b525dfc5bb177d2f0e76c83ca96731994237816b8a9a05aa351cb09007e2ce207fc2b701fd121634f84850d4527e6031828a85c70da4171827681ff2aec07f839317860d0c10289f9076e096476b82770bf61b7c17c807b80f60a2a5e1c2b5149d2e9e1c98211148d2e062c685930c0d2dae00a802702d12d7624c8041003205a24d0c65f02e626824cfc0b1035502b61c580ac8f7f08fc11a8e668cdf0e2c76440ff856e03fc55d443d88ee19b431c882081ff0f3407f425b8d6a1c3a0a7c3b30aa6267c70040ff81fe2e02089c6d10e1d03fe1e8814f023603fc10282490496096c0f240ff93f2053c21e811b13f23be412c828b0cde007457f83930e1e1b443018605022606844e6821304ee09d42d580fe8227096414580691182018c00e8ef902361efc5ae8f6b02261ee25aec00d002e0e4c109827704ea17e406f47bf96ba2e9c58f8bc307560e2c39487910ec519be387825907261b440888f031f12008c13a8213139910f608d87030cde10f4580476d87662daa21ecaa9087a28ca337c2bd062e19bc460443d87562daa0a7c9f91df209641c9811b0eda0d0c102824904963b5c13b81d10b4a178c2fe814f0e1e10f43df476d87a227e412c828b03961db4460c2bd06291db64fc81d103463be457f8bd90e1e0ad436882590726230458f89cd0eda084c2fc827697b307443818aa916020eb450a8ae31b262f423a1c0650e852e5e0548b9693130e2c2958988961300fc04649f985462a022cbc65305e9096e4fc820507262f641fe82f30d6a169c0d9816302b23b5c32981fb04b6162c2cb8b0897b327e410281fd06d20afc0ba8ed70b4a036c0d980c50bfa0be42c985890d6a2c2601480830ba925160328190829f27e410285d30b92173c35a808f07fa053c4128017003a006c1608ed71612037a337c2bd0726251433c867b0cde1a9c17b8f9703ca0fec0d0825c97a314ac1c587f90db92f3e7b585d7177f16f437c4bbd8cc6106a5ddc36904e927e61028393008200fc4fc450b8a72142a5d7c5bd0d1911f623e8516973f15341d982f102fa267a4cac3af0ee51db61c581a90eda3bcc4ca4b9b85c20dd25cbc731024d2e5615e8675062d2e1e032819697030adc55d4b6b84b20a2c0748b27117d2d66032806303992ce600b80de8ee71dcc593ceb31c0127361e289cc9637152c20e4b098be6166a526c11b03d5291e06a827493f33b5c1b482f28d8f14e436344ad857a2514256478f829a1e3a4f2caa90652293a4efc2bf027e0bca4edc6870df127660b981c4895b0af476683bd0daa12b24ebc6051e9d273630286030f71271e323820d05f1271636f82f6938702a40d749c18dbe0be24d9c66b1021269e1f984bc93430f4c4cfceb30389099e1e982670389111e27e850d088d26760fe87e0932b37cc5df493b874e24ea4c4c6dd1de6049a3c8cebb0f211e2627d878884bb1b5412e8374928b0e4c109864705e91dce2a9877292771fe440182e90cd51e6e06d879a926f0ebc0e34931834a0afc765491f8a560e2c48f81ac90470434411415f82be3a4a3c5c78b1005247e7798ec2836f06dc06d8e5291f3194c17b48f182b2057c01448ef86d20a32476c3951f2523ae75c81c691a70e4c1b482e104e922660b181ec905b15fc809436f86d20d6c1b780fa904f2bd40be8a32904b0da41ad82f49047042c01448218582188a3fec2f505ee012410d47ed802a02323f2c67320891f8615f80288f7f180c30283c50da2068c2af8ed50f730e4c7658ee70582166a3d8c5350a22123a3cdc53d03791e3e31282fa8d771a1435d477d821a0a3a3bdc3c50da21a1433f80fb9dce03ec1ba4777874a0e845b54229808e08a23bac2c106e91dce07581c68edb2efc0568b1e8e9f007c0cb461d8c3a166a3a1c06301211ce6214841f00ce3c62394c0ed0e3f15440e3471d842209e216fc2df06e91bae2af83c70df11b1e0b181bc8d7b18142cd46bb8cfe166a358c25d0bd919c627384948cd71e941e546358a9a071a30dc3a5038d18561cc80db04f5176e30185ec8b6f0e6406d8ee48af30efc1ba457782fa15ce2a681c48a23143421f450b8726058c06d81bc89d3083412940af8a5602ba26dc7bd0a563bcc05744ad890e0c5a255c20d0b35)) (q (ReplayFast.packedGroup 6 0x1404368868b0d2a166c3568d6b0d4e32746c08481124e022c6b5802706e20d9c280836d0c4a167c01d8481097e18cc65783e1007223cc0b6843518e60a2c1fe8c3ea08b091411582411a8a343c3d490391ab616e40308609044a1de43ca8f7d0936361402186d306ce1404368836d0a1e15fc2d7820d0d161a546c08315007632bc09f816d0d5a123a304c2451b0a1b5436882810c1235f281cc24507b61b5436981f9207240fe2cd85ad1af140f61408610a073170c6be46098b821822819cd5b1a8a101c628502f8b760932815c6a91f39409629a8e519ca2125a4e6c6d113993c061de8f0081771d6c75d879701763b0a117c32b19a101561178054a03f0194813501981a2110a80ac42f0889404e029823500ed3df62dc8f7c89ff143427f848ea00704dc2214c8d803232327fac0d304f13fc60ed81689fd706b41c38b8c9fcb14cc0de4ebd8a5a137475e474b9fae17f436a874a9fc7190c7db4fdf8b7e0fda2f6c5ef0bd9192e2fa864b0dc53f761d987ca9a470de46914fdb8a82132c2b34fd9870606b25cac33d1729267e294899e97af0df45eb45db84c2176a6afc3b117610b1e1638d5e9c9b0dfc7264fb58b923ed2403c061100d3f561ca88f1133a0bea5e1c37d178535760d28d5c8fef15143fb85669fa30d5451c4fcf89aa40ca7e3c01f02d13f161c381ae8b630e7c1ba4215842a16c27b3c5450a8e2d825ebc38717ad2f0e5e181ae96fb15142a3854116f91f2677987c89b8b0b0431f8622926f0e947b340eb81d624da6d1c017001a0372094cb0509aa2b3a08fc11f1b4604a46e24f799f1236f26d0cf791b79047e08f81231b413ede1cb86e28fef1fdc3ea4f8b85823e2a7d8c14302d13e0e0fc8f829f5314fc3714bd787162f5a7d2c011057e057462d46c7872a1b1a309c4750c253cf61608f3c8af3068c2bc4f9398a208fc6944f9186fa06ba7c4ce8d080e3a527c1c1fb04ed30fe61f8f909ca70e54478899d1ca53e0673c823f1b793dfe2d385a905e93de611a8e6c9eef2adc2628ab89eeb2bc42628af89c5f199471742e387260b8a49ac51b0a3224d26d9c3971d7e1b8a0f9c54503e51efe3df8daf046636ca7b9c53b087d11f615f847c9ee31ae417d447d86da0b0423e4f6d872a267417b82f503f223c27b0c1f90491082e105804a81cb18c40724f5f819a00a27a8c2bd07820c52309c2bf0c25066e2d6819a9e97194417a4f3d8c7e3e2a79ccfb112f930c631f8c30968f147428f8519168d3cde1ab86f89e570f0437c4f0b86c20d5c17d4f03878219fc6b64b2586fa0dec1bf8b249ccb151c73281c491d70e944754f018d761be2577c4d114210b9e57784cb09a22baa16fc2e705bd397636882bd1cb93bc65208a510656290a76fca4509aa2942577caf7098a2bba764c36906b60bea75cc56303d91f8677387e106e93a4e2c5857f0ca5165e0fc81fd0b32161c2cb4e59825a0dfc76d4e578fe6071a729c1bd005213f40a54e3b94d6132c53343ef87de2bdc2648aca9c370bdc30b88f9986a23e2654c97d065625b23a7c0170e9d18de31b8ca89bc7378c7d284429c3310747778df28c4f18ac3134e159dde1b7216dc62505b5209e4138aa89c27169477f4def8682414c0bc421f8b5a087a4e3c347138d291e1038a469bcb018c76f461d9daa187428b4dd983fa009400d8193063d2c4e0ce819f1625375e29b848e901705f4405479b87321e6a6e7c9f901190fa629c839901aa0fa267accf51e3537362ae8fb89b9319ec0c94da5809209d26c8c2c31b21366e1bf86dc84af095c1c087409b2f18ac36c4d93870a1b6a6c8c3411f310b6e0a682da8ea7003c3a94d8b81aa06f24d0c3bd0766154c7cc89a1062d360e1cd83749aff0d0418b4d7b8b5a17f2695c6731a5535de2c086549ae314d424b40ad871602b26b6c2c5062d35a61de876c9ac70ef477c49b3874e26ca6afc47b0c451bb669f86ec986f30dc1244d5d8da60b1c1ba4d598b1e16543034d5586f2349a6a8cef104a1353e3208ee09a0b3b24761814d1a09352e1c28df29a8f338477982e49a8715746954d3f87162024408866b996619aa69dc1f9049534be10380d904f134ae2708fb8859f1fe43ac83831d920b3c7614d27874e348e19883ca9a3f1e7440287ca8f33198c1d6819f0aa6106c3cc80e904aa0a2a68dc25120e20a3a4edc3c113b5345e40483d29a2b055431682da97e716fc2cd42d98c4a0b621dfc3bf17e5344e0bc828f1a230da46e44d0d8ba60942593cb27067e0ecc2a988bf038a34260748173201534163128c2e9a03070c0b9831b1f321bbc4774cb3871632ca67ac47508e60b22051c2870145202e1d6866710160bc2674c2750b5a33a2678c2591dca09dc02385a9043933b631b8f8a99d3010c10e4ce78f22202470042d983fe0b62672c5a904f1191632286370d7933861c1852502aa06b2669c79f19a30e841e5479187161e42666c04102cd02b60568ef31be515de1d585768ecb15fc32a46198a5618643b24cc5875a2ec265ec75b035932ce3ad8ebb1d920b547614cb18b4e1952656c01100320232313c52b0c4d32a6322859a993b121c356863387be123a318c047008a0bca2bac6330aea18c2649c3a717611af630186bc992306240484c8d801a05a2645c3970dd21b8a644c0e718b532161cb80151d7e320e17b804905e9) (ReplayFast.packedGroup 6 0x1fb638885d30fda077444e82b311291fb600e87ec9037224440d88a7022e228221cc56f0b0a164c2ff852f07ba110406d80d310ea10e441a845f128d21d640d845f114121c600e80151f1a01ca432c3db083e210e39a8862900f24ac308889e8fcf08b473647c98aaa12e23cac3b71edd1cd604b87348ef30f04689440d9f1210342098e888edf10146dc473d8c820f7c6eb473788b622822b7c52f1e25025e1ed83dd07be15c42b7856b0072025c28b473588d221ea25fc4bf0cdd1afe15e839313691ace3e483ea8d5f07d40fb87408cd30e9c1e546118b3a21ec30684398a5e10e2306c86508a621b2304c56b0ade3b522f3c875098a21c22dcc87109a221fa2dac45b08ca24ca2cec45b10d912fe77987aa889718940a6891e88931b442ab8ed488730f742208407815226221f6c5e30bce0a421f0c57f0b1218021c4c5bd0d56175217fc3890a3a1b72113c6a70b561b7c7ce4037887200da112c0ff135907261c58edb0f5501862b880608377112c64a40338daa1b440e49071006504c60988b08806700cc0dd8d78841f0dc41b386d1051618320e4c0331b1206ee36a86cf1af50186362820e80772edc5d9862f173900ce01985130a021104071843e807300e420784031aad00e669e84091a8100ce03082431afa01841218039037600ec687822b039200cc03585c3066e3c6421484e3041f0f443494033848600e41158d5b041e01e4019420f848600e411585c1006736146ad85b918a204bc02986d11a8a108c0199013100e1cd460f860f1eca089c3338f7c8393343c36a837106ce1b441458c8f0c2240342e18d5a83770184121803918a2048e2088d44807701841218d0f007200ec66781231a8a08946284123848600e4628822b0daa1b4c0fc8d45006635f40918d5b07b6170c81f41238fce06ec6c286b31ad500ee0308341068e090c687803918a208ac6a28033007610440e490130246101c64741c987b600e462886d50da607e439b8f111afa170c2cd83e10b3a083c65781c91fc1089620982fe807731446a280331a1e356c81985b91afa00ec64783ed02461de439e9012807716e401980530da201a420390130e6e1cd4788860f1eca08947be828109363eec79f8d85195e3fa401d8d6b0d7e3602203c11b0edd0bfe3628d6a80c300e40308250839311fc7ca40798da61b44345868d09360bfc3ca406180c214241b3836d0a1e07e42d4863300f217242de8317121e0722089c1131595072636786d10e1e1c440ec819482272a7c1958ab080f307e42d486330226182403080390daa1b4c2cd84071a7a00cc3348d0702e608ac36986d100f2197c355868b0d1a063417f8449111a210c1e98553039101e66838d671f0a1de439e8078880f14241b386d106da143c357840711e60c5c2da84bf0ba624bc483866712521b0425b44bf86da0d9c18b822b0da2242c36884bf122a256c34c84b51a152456284850f0cce198c4878950897f0db41b383170a121b4428784bf121f12d425b490b8606245448786610f2916d62da8d9c91e71aac35784070da61b4434584af0842218a3cad0691ef91abe11586d30da2340c2dc86af1aa61aac345868d093612bc17f810f1f9a3efc7fb46af9a0608ac7c287790f2a3fa46a086c11fd212d46a041138072314408985bb18b1044e36a86d1022519a62008d87021d18ce36a86d307b62fca304c03904a207e42d486090b7634c2304c6d50da6166c69885b58da22e02089c60718b101861b68367062a00e411585090a1e07e412885a900c2044c2e485cb0b7616fc260860918be34e468c8cd71ace16d425a8d748c130d9c1b683151a6235843048633181232fa319c7e719a9182625a810e822707e41b68367062a00e412885a900c21b54369859b02261b0412884b5022516ce181830b198512fe48a890b0cc2243a25ac6cf0da215c4387422399fe330c69087e71a71044e1ed836d06ce0c54115810f0226174c25a8c4119fe330c6928d210446347225ac5090a1e0f6c26084b5197e341c6858d19093a0c1448544b587b6043c284850f098212d466b8ccb0cd2332225ac3db0da20c0448a890b121e198462f8d671aa635d4111c0330375044e284850f07b613041b68367062a1b444838929125e199c69c8d190602335a087c10f189a355c2038d40821f043c622840d1a79043e20284131891018636a86d30a121b442de86950d1a166c3578fee80bb1b3c08940398072091481c80599ab6100c6a24039848a00e402c8d5a8073091411580390c1e09046948d0f00ba333c7b286d100c216e409d8fcd1efa0fb414082ff021e126c7dd8d7c80b3091411580390c1e09046948d0f00ba333c36986d1097e323c142805907da088c03e85b305fe12d46c244bf848a090411580390c1e34a4687805d199e35f41ff84be80bb1b54368805d1bc20c042d98223207a35f225ac4b50d29043e17f82410c12043c6434609845600e4307807d021e325a2cfc6d10c0d043e09a810e897f0db41b38241062e0cdc045876e80730904122822b06ce0db46948d0f2072356c03080390cbe1f9c181807d062e333c83587790f2a3df424d81950396112c64743e18daa1b4c0fc859b1a8a16bc01d8d808073091411582411a1e40e46ad85b900c2010c0fc8d850c1208943bc87951efa126c6be85c11a8a41143d486d50da6))) (q (q (ReplayFast.packedGroup 6 0x24c02a8d0e80b3014c018803306be0db417a82f30082024c03380791ab5014e02c8031006633bc694806700fa014c1689027195d01f6033803306be0db481382f280a700c40198cef1a5208e436983670da20db4029831d206e171418a868d0d4e35ac6a285010a1e360424784811741014e6878d2906ce0db46c2831715a500c60198cef1a5208e462880310246360470b87690c1e31440198cef1a5208e436a86d11a1e014c03e8d851afa05bc2e08d5b207a04ea091c03304a631446778d29047208040918d0f02de15846c242018066094c6ad903300f300cc6778d290472343c2b08d850d4e01e42e08d7c82df343c0198cef006234a411e86d306ce1b441b690370b8a333c18a83010d1a1a5c353816f1b010156020803319de0064033816d1ab612346b5840500a904be52f812b806633cc1358c76806f16740198cef1a8a00dc132820118a21044097823b0256014c687420186e20d7c019827504ca33bc2d1803d1a1e08b41008769049a15b46ad424d9eca100c82d8ded191d00de2ce8d450b72167401b803300c333bc1168d0e806f16746a285e71afa01846b5803319de00dc63986d50a021b3c2878eff18ce3f5c6c08611090209345d946118c22083c01f8de88c23018c10745e78b3a35e22dcc40f00c235aa2dac22d047630f22cec6cf0da21b0c1e887108b1b1b4c36885bd0d1515b603390048ad31b4c3688bae8ac30d9c1b6865f062e2e8a230c47109ba123a228c259077a112600083748873000476643df877631721eec36906b60bca1edc01501863d7a15cca4314a20cc451f417180223eaa04bc0151e061af202dcd5f1d663d6200ec37d045d005600e8861002a0adc40c40278a3e0ae40b88668802b025c00a81090b1a0a3a00ac439004e016c273809703ae21ec0e780151142115c44f401580b6130c04b81d710f6009c1ed85690a3e3aa400a405b88720f7404b81cf004e0f7c02d8490802b025c0eb887b0a3e073c013843907ba0f6c2b481a307be1cdc39e86410986138424b8449029a1f5c3ad8eaf002911262ce85668873025c01381d707b6007438b43dd812e009c0e787ec87b721ec00e8929125e14dc38c4097812e0f7422483da87bb025c013801d03ce10e437e8734812f009c00e809707ba137c26e887b03ce256c22843dd803a10e40f383db935a21ea04bc3dd004e0f6c43d84e5012e218a1edc01d0ac60f6a1eec01d087221ec1edc1e70ac222144da402788c2009c00e887b125e1c6443d8027125e16e42b6402788c20074430802710f60f741ed888c87bb146449a8895055a23621edc027003a0f740f3853f10f621b415c84c307b6210a1eec87b039e228c0d180270d9e22342a283a70b6a14ec76a855d0bce1f5440286dc804f009c0e78806804f21ec00e89ad03cd005630881a9003a009c00a83df1232247448d86cf0a6e125c0a6816705e206b458d8905070e239476688d087b70f6c21083dd0b6a226e09b844090db1f54402886c8e6f24f444d88a68cd30df4334456d8b6a256c44a853b0e6e15b449480a9115e235a436c01d10c22234649886c9137357c44d472b876a1caa499c3391e8124ae2a2841c907b0edc77c481b819e09d2395c3390f651b765d8886c8b3b147c41e45859c9208e41168e66803b00742ce887a8adb0f742208585088515a62a2892a83771cac36e402386e2257a00ec4390ada1c2c2c681d903be10e400e80230ad20784088881b1daa24f40dd858d07b63582492c23b045a36ba490ce37046a36a2230c57108710efe08483be88a311444998461124911462288457124124ae2a189488c1b3854700458d87ba16342618b8117b221ec30689510a763dcc49484410bf624ac05480d1115e235c39b495197b221ec5b581a912a12dae5ec887b0c1a24ac4ad873691af147c2b387d70eb606bc1c3845b11ad164e09980728b0b164c2c28b6b0c01307e12c8c0982120a2a5f9c13305152f662b8858c92bf00cc13b48a792be1844453458d887221ec2c6858507b62e0449788430842107c2eb808b12552dae29d85fe80b7009c00a83df16d6016c0b3495188b624f2497c6fb100e2544368855f125e16d25cac10903d925464a886fb136b201c4d6c5b512b70f74068853d088125462b188f78e0607aa44dc89b0c2223da451c51f0a32228a4a3c171079524a60d18928927b22843088946915f150c2a388ae925f068429e8ed4925721b422e881892531b445ec49278a4a245e3168ed28fc733843f1848a922b0344363490f9d8e2352485c53d01a206f244ec3a71139241e1ce81bc90eb0e3443a48f38c860e5c17b489d86f2347c693489587ba17ec0698f089123129471648858d9e068429f8ed490ff3b640d647ed8fda20f243ac2bd06720bda3f6c5370fd921c615e833910cb0ed418a483587621fda40dc1a1100f20f43f6c61111091cd604b84e5100d18263eb8ebb05c9179e2f385668adf0f045ca4439887215bc38388650b1a16141ed85d50bae022c210456f903210e429883dd0c12110401180150ade17ec06e81df08be245c15588d68c1310e436788710c1110e621c84490da221942c6858507b61c1438086090baa175c0d184210116078a224c1a10a66112221cc73508721fb4492845312411fb621c886507b610843f6893d08a6251a3f6c6110fda07840ec81df1035) (ReplayFast.packedGroup 6 0x2edc6738b1884b70edc011800104b20e34773804512620a3413985e3041e088c2dd87950b0a092c11e80bd876e287403ec76d14a9008e1c6836d0d9e1b4c1b8803300060bd417980bd00fa008c13a85ab0366096c32986b70d6a1af4349425b871a0db401982f3076e0dc403e827503660bd401185ab029a189400186d50da61b3c3688649091a0a3438781d901ca096c48f88b30eda257212dc88f0eda2292072c10f0af616ec20f407d817a0e341b6803305e6053417a86250daa0dc428986d30d9e1b441db825b0e1a077c0ec8c6701ca194c600807d02561a644c2846716411a6648f8be313762d8c5ed83e50eb2267a072c6d506da0e3401982f50d9e096c63381df05e6053431285130a02194421f80e502561a6212dc38d06da00cc1798371076e01f405e836d071a00cc17a862505e61b5436786d1076e1c3c12d8c670c9204ac35e86bb03a21af401983710da20a2c2c280e9171e2d4c75a8b888d7b00cc12546bb829a1b3c35d8b5d1f251aee5c6891f162d18c61488c63047902f61db838d03c2076c31880330daa0dc436786bb004602f413a46bb86da00cc179814d05ea1b541b886cf18ce1aec095807d80fa0a2a35dc6250d9e1a66500891f14d918c61b6803305ea1b3c36886470e1d039607286311f8d1a4e5ae84288cb705f4193866507563b12322c4c7167118de3f981c48c6714b43c184e50a1a124230fc5fb0c2917b613085ec8c2315042b6460f88f2061425d45e78d0619f408745b981523b5a2d9c7cb0eba19a22d1c54701d516761be887f0cd1166e3ad8ebb0cde3b4436d42718a4a05543f1426f84de09c41ba458d8b7a187c087419b8336110a1fcc06b07f115ee2f185c3021d15b628c85668ad3071c005c66f0016049a2b0c36d0d9e0d7c01982f30cb509fe2aa827e8623185c3538690814317940508432802b005418844b5802a3c02256c0151ed912ae00a8fd4890f00546d94413802a2672202c0151ca50dbe00a87e0863b00544784319802a18da142c015188509ae00a86bc84a70054322424d802a12aa11ec0151045088e00a89cc841f00543dc40fb802a03ea100c01506dd06ee00a84ac8363005435d417f802a1dea055c015015505be00a848682af00547a9413b802a3afa097c0151e39030600a80c0824700547c34121802a3d5a087c0150b3500a600a8028806316cc0188cfe813b00cc69c8cfb05a6367a049c51d0a8a06ea03ec0451c9d01e603e8d3880a704fc820403b9dde0f4a01bc32319a100c61828cbe800700c400181210d9e1b4c01b809300aa1b5403c8053021e16942878501091e00cc367812f18aa048c04e8ceb19f2338c209803a8247143c280848f0d9e34d4091803a813b35bc6a48d8d08260272097c033025e310411c8c38821f1b4c36a8053021e163c2ec410f8da61b540298633021d04be019823b047e337a087cdc70d9e1b4c04980550066043c6988cf71ae6366404e8d4c80a700547b0805280f300dc03c41239a4a34742098c4080f300cc03c409380660d7c1b682f50d6a01e612485dc80ab1ad4658404d8066013466f8cf905aa327a026ccb505a60b5c65340398b4a17fa001c031006e0154090835f0daa1b4c1b385010d9e1b441b6850f00f20c5c32f86ab206e16340c6809300063d742ee8711041e161c7bf804d03be03a401c812308362b3a091cb73161a2d9c6a38b708007015401b812100f20db41b383170d5616340c690370b7a0dc400186d1051a048c01c88a9125a23a402d8922824700541b8835f006609d436a86d30b36169401c812e8127015401b812100f20db41b383170d56017203cc0650a12143c03c809302461a4c71c84b7032a065c0ea8011011d048e04986cf0da2048c7d681d90e21048e032808f03c21c42049c01500f2019436a86d30276055c049808f0b92173c0eb81230b35055e03285090a1e00440098fad032e075c25b80950b9e18ca09dc07900ca1b5436985090d9e1b44287813b0022004c7d68197096e18cc2e7871503aa025209dc01500ca024c04785c90b9e1c542cd81d5024700940c8405580aa048636084b480ab00dc1b3836d00aa0c5403c40558a1e142425d817f06e20d7c0198037000609d402a8063026a0254047822b0082143c28084910a12144c786803306da0d7c179836706321b3c22080390246088c0908dc319b504860908301060a3462091cbf5165a2f4c6028c070362302a090cccb193615ec6634059847208b467f4055806e000c02c85a500a901661b8835f006609d436a86cf0bfe01561078d88809b005402680538b92408a026ccb1091d000e019835f0a120d9c1b6850f007e04dc04a808f0456005c00c801b009a019c0328063062a073402984b900f201540d98fed02ce368c0f181e5086a3dfc132870d1eba00e400181211a9901561b38509039a0db418a803300aa01646618cbb05a2326a02cc03300b201f47308cab05a233aa03ec03319f60b4465b405986e20d9c1458d39190e349467f84a1050a055a02ac03306da0d7c1798367062a015469c8d2519fe330c250830b17ed015602c805480f31aac2b440599512288c0be8a9280ab32fc6658cd70d321e32029c0150daa14241b6850f1f6a419c2b885691e5100c601b8033049600c40198cef1a5208e46a2805300b22e7416982d11b0232bc020901f199e)) (q (ReplayFast.packedGroup 6 0x165400185ff0b0e166436786550a02143c6c6834909ca09cc249403187a2008c1d486cf0b2a161c2ff8d790b2a161c36785ff0006004c2cc81fd00aa1aac2e9831700b204ac15488bb117a013404e8053006101660fc88cb116e2334192805919bd008e1d4835f03fa07e40118061068a1ad417a406187520d7c36785950b0e07f40fc806106863d8417a82f30b2e17fc312814d02c60ee409588df123e225a030c0230b1e161c2eb402387520d7c36780610ac2008c22483390a11112646281fd03f20bd417985970c4a05340b1891f1125008e1d480610ac2112440e834500460a8c45c4561868634ea284c8c30da2231c2c785990d1a22f43318d8480c307e4030444987520d7c36785950b0e07f40fc85ff08920bd41a18561003607e480388450b6a33ba224c3a906be1424224456182562122284c013004a07f40fc83450c923fc417944498d9e1b440f0870e87530ea41e781fb003607f41ba81a100e60ee60098021026e03721d4c1fb03fa0f3c1ba83d103f23fec7b0884486930c344ab89010c5a2532186c30d11f618a447f430d8c5618bc4a5430b83f607f41c78448860717ec1cd8f8286030ee41c88ee685c3214c0aa88388563006c01281fd032623b40cb422183fa3eba03cc221102a01e419082e106020dfc158830b11aa0c2c1d2830285630c04170807906fe0c84158884506820c3442c43018e0e2202170c07910ba0d2415a884484e7004c01281df02cd01e642982210752077c0ec8815060209cc42c8079054e0e3c4244273803600940fe83b504e60b821d4c85d044220541588300861b1e44669430186022112185c83f03a620e2181c79d1d6e1ca443443018026006c0fc8c371a750b860fe886485af0e941d388b485a3152c6c782838f222022110c1d703c20774383870110a6220441c885d107e22241d28d3f13ba21a20c8c641185d01e603c802500261a4c0b382e103f206447738cdf19fe013435a822d1a7621120c8c2d110ba0e8441c8383033a0aec03c802500261a4c0b3830111121b340c883c3109e08840b98cd10f3a1e143c982830619088642781f90606088442282d70d56092a16bc1f90616382c1d48e4b02aa1fe416b886f1d863a1432088808617199c18588731bf205546a1886e860707e47018e3702aa0b5c4378e690d4e1adc7358dcd0cce21ca0c8c85d10720e0c15d801b004a064441f88d510161e743cf8873100a1d6c1e98ce10cbe21bc270847103ce15ac25d4301878e1c040f342d38ab634aa168c079079a0094009869302ce0b842c385991dce143c36785010a1201342b0800309ce3c6c3a58d2c80f30094009869302ce0b8400d82d303220b541dc8ee70602214c02682d106061a9c03c4301804a004c0b3885319460c0c65b86a700990b56429832310b90b4e34982d510a60094009816703f20c9442283011bee37d418182d31bfa1aec6fd4301864a21140fc8301060a37fc70382d30d763812168c1fb03fa07e419182d110ba336c1dc837485ab1a4c0fc869906020c1442982d505a21d1c72146998d2607e434c8e1105a2214a34cc1f90d320c9416a82d1108a38746e186bb8d5234ea34cc69310a50b86009802503421a4c0b3869910a6009400d81a305c206440fc86bb19fa33746608ca506160b5c69b86a71a651aee0fc86bb05a232e41808cd88d7732841808c988d332164170c3650346006c01281fd05c11a4e009802503fa07e417a82f30c9205a228ac1a10d9e0e7477345038b1e16640fe831506360f04345448d90fa214c3158880887f1aac2eb42e1862a09ce6e48316842711a422d89e680fb06940d380290b263f0203dc00100fa01ec10980d304b711b4112c45b12e9084e03d820f88b6119456840bd876e23ba03dc07d00f602f410782731381083e1db838d017a01f40118ecb04b23ac417186e3008e3b8429f8bf3042102f603e83b700463b2c1c68ee7126209641078eb102ea084c14680bd087e371c38686c105c204dc060825b084102f612c820f00fa008c1db8931071a3b9c05e822505c204dc060825b08450b8607f897a844b01f412c8eb1008e0edc011838d03c2077c2b8821101920dbc4fc825b084d08467c7828a817b09641078eb1042601f401183b7051a088c765817504220a2c09980bc842307840ec809505c1083e03e83b704b20e340118ee700f624c413982f90b56084406980db019203642f9836f051a083c4fc825b044616ec81784230f2a161411e8225091a15c4206421180f601f413982f90b560edc0118ecb0bfa178c47740bd81fe140c22c89f080fb0e3412c82750046376c03e85ad076e20f42f185bb041d01f61db838d04b209d476b821100463b2c03e84130516040c3c380bc8a0703fc4f440bd80460edc1c68ee704b209d410889311dae0a2c11e8ddb0b5a20f43df8223017901f61c6825904ea08441db80231bb616b476b8ee7126227e412d883d1ede178c111823d020e083c2dd87bf0a06109c03e840d16ad140e1c6807b1bb6096413a85ad0ae2140c2fe86e1037a0792281c5710f36079221fcf6b10790b863df80bc80f70964011838d076e01ec469844884b701ac145407b84b2096c758838d076e008c17083750a0601ec28a843e80f70edc12c807a891b12345ab425b876e096412d85f900f510362068f79081e1dbc6da448d9772) (ReplayFast.packedGroup 6 0xc76001831c84d7000c13542538006094a126c003049908f6001823c8377000c0dd41b1800606c2055c003015505be001816e82af000c0ab413b800604ea097c003025d030600180c08243000c090410f8006043a014c003005108e6137821a846704d40464061846608e46d3400380c2099400144618ce61baa228c5211fb9112623884dd09750c6618c8539025e30ba142c10d021600a41428d9088770944021824a879b04f402b871a873f015c04c872086e30b0c707436b873a3ea21afc011001a065a192c3a70a8a1bb218bc5430a822f0218ac3bd1edd0c36198802480ab17ec02a8ee086170f04688426f806609ba181c3ab08910c060aa892683fb07f42c641918a6e064213fc4dd04fd0b7e2ae860e85af0ed449940538a5a1182022c04500a50b5629d864a82cf0d8c0b340a188760282155c5f30d6108ee1c58d04836f06840db4221872a3202100c36b08f907ee1c08d968027004c64241bb867a06ea0fcc2c11861064e01982de82cf0dc410040df8ab63d3c2f685e680f30b1431140599dc217ec06d879b00ab3c5c13c404d8a3a294a018c475092100964a3856680370e6c2fd8754800721240fd81fd0006000400d83cd0041006e1c78f8303f607e413a801b01b616542c385fc80370e3c0fd81f904ea02a401240038006006c42e40259072262444040218d9e360a00dc2a1109d000e42485950b1e000c41e859f01bd000e42e884900060f2400d81a90042006c0d48003079200c40f6401b800616542c381fb03f2006c41c83991f0609d406d85fc8037015440a400383f607e411d883906fa000c00d83a5045a23543cf8791110207ec0fe81f90d9e0e6c1818275015200040f78375078a24fa00dc32503f607f40fc801b0d9e0e6c1818275115602a429480010b622f0a00dc1f903f608ec19280311162116c456400380060acc4224003864207e40fd823b064a0f242c38013003600940fe8d3b1ec2022c0018079009a059c22882211f320e6c02c902b032612bc24a4079864207f41c984510d2601e2139c3c506e908ee1cc881a845b143c46a41ef8a522f0a0f4c921045a08ec6d640df876e0c2a02ac05502361b3c139839b01be3b9c18581e881bf0b541cf81ef05560edc06f41ef85ae0a8c0f742d584e60e6c16a805502360c341dd8300861b09cc1cd82d505ad0c0628a81e485af293402ac2b700a9037e444884f0ee620fa06ec2ed0695015606e81df10b9008e1cb85788043004c010802301be015206ec11b0026008416b80dd01bf0c0c06f42d78236008e0fd81f9004601541cd8274804707ec0fc839104ea008a155c1a30d9e0c020f7c3c3109d04ae1be8529035902be264821880b320e444088531a8e21ba018c12b00b200c203cc87d06562162018c031062d01664408059015e20e42c38013004a166418a8881025607bc41c405980f204ac02c8692825720e4095835f110104ae05788390b0e004c0128599055619540b38ebd02562202155c839015e0c841be82ab110220fc43e83a511aa3964249879f10de189418642ab90720c8444081d7102a0aac424839305ae0b54444435f8e020d7c03c43498c4a0d221afc3211112016416b43158caa059c75e812a861b1d6c1af41ef87260c52057c881015e20e40f781d7056e20520f7c0250036064c1be81ef10fa204c439883f074a1534246830d11aa396431b82cb0f3a1e7c0bb817b1d6e1d6c2b4448d90fa0c84195850310b10c36295837d061a200c24686da861b0df43d288d5107d01661c9805882570c34095891e815f1c0405742b186763d02057c0af00f20ac419086930726018218bc849054a211218ac1fd03f20bd422582f2856302bc03c858f003600942cc81fd05621a5419e869306ae0c540c9831700f21a4c1c988e103ae165a18bc0250036064c03c8693072620e40fc831711be07e441c8079062e075c1558832862f0e9c1be852b0a7d0ac6057807910720ac41c9888100f2222416bc3a70ac10ac60578079056220e41be88730b42075c16b888907961e7440283168b4316841d3837d07961e7440282f1119a0aac41445a191c2165e15588368ac30df40fe81f90a56124c3c7859c8a7f124c3b5859c85630cf415840af907202bc43e85990b1e1a2c29f832105630ac418d453f91120e9c29f85b312a514fe44483a70b32163c345837d03fa07e4295853f09261674312862b029a23f417d83570726376446d82ab03ae20c229fc3a70b650b463d28668815f20e41be81fd03f20b444ae8955122625642b083a1003a124c3ce879f0c4a18ac75b875b120615dc33788b5029a0bec1c988e1015e075c41b42d1874e0b44334879d100a14fc3e589090b42250a168c87d06562444484866105a11586489832b12b114fe4a782f11219143e1f2879c8a130dfc198890f0f4d14067878fda892730541e542d583460b52224c17d0c890ee6268856c80c3008c03043a98a3a159a1afc66f0693053475e432583f60f0c604431785e22162170c421048e107a139c2b704e50b5636883c71dcd09ce011885c82570b84437409d8a7e241a018cf61004607ec0188055026a0a2c14783c51ab1018642e8059855a212202ac055056e0ab440f405590560abc467404d85aa2162018c03111920ab4471403185360a844674023879a0ea4018805d0046161c1d486cf0062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ac2688a64912b201443c4893a09a12da447c65102ca3192446c13b1041222e5748a871eb228e2444c45b14f520ce7e78acb09a22b12346c3ab0d191f9e29a8644847316b411c42ef85de1f9a308c4c50c2116361e4858c8b3f0ed42cf4637874a20ca098c06302610ac61de82b080d301a472a40e58bc603921b2c3a50c6d01f61b2807c8c630f0c318423380c608ca012c51d06fe0092442c51f06fa0092441c4531569220609e839e907f0a5c53147b3854229ea360c2a114f1191e21e8647021d0fee36286c10495027618e809c83332c9441f8198866f0634343833684bb0e3c15e859f04ba048c0c783fb0f6521fe5ac8862842711b410940c5818a06cc707485b8cf6216a43ec45312e921ae4358a5090f721942eb487995462b941aa8ae890e70ed41ea486f8ab61bbc26047ed978a1fb45e346e1822e2b0a134c6e10be209a2436c0691e4921ae4ff8a530afa292a434c5a519c921961f885bd097913ee27d8fbc90c712643c382f890c3156c4ed485989be216242fc687063521761ee8ed690b71a1c38744918082124242cc12107e2172c212445d88ba28b242aca03024e2a12429c41708320942428c2a3144203b453d4371830e0dc2427ce39096d212e0e581e4909306947994845840a209476b427b84f616b413a484387aa17ca420c545147120fe1c28383166d1e063c08d928d3b2ad408b8a2681770e2c40480bb101d0c1634e83050d49144632188f31906039a27ec4fd0a2120ee7d680e690571bbc41548398ca2312a41bc471096e01b47dc4833874e0e845b644f789ee0ee2418c53b090d20ae15584aa90530534635482384d6037a40fcc4f089631aa2b4c9d30ad1207606c84428ad315a44fb481b86fe0df44c54819834a30ea3e5c7cb102f0324014411d823a25da139c6d104b209ca40ac3a51a452046654896e8ac320442b08a9c902315844084813831e061c014481195560cc4544480d901a2ff4609862f181d20366088bff0c522fe2405c32312d515a64fd862f13a915862b48560900f0af418f45f38bf217cc08747cb8f9600a21fdc6890d020fea3f9c44709711fb67558ba4891718a424546b78d6e1b1417b47e780662e6a28dc51d0a362b6a3f1caaf06462a6a2e3c5c70b9a043a2cac3c30b291f8623b84ba8fbb3f4c15547cb82463ba23a4c2590e911ee623b86228f1f158c38b47498732291a01bc379006d031606287488f1b2c142688af28f0b2b942688ade8ef70b0c010477387e610823b7c3f309711dae1028ed704f21b7c41246bd8dda077c35e4769a0520c6a3abc2e715e91d5627284208e972bdc1988a928e93035401442e988ea0ba20bac3c504b20684010839b0d9e2e9c0ba89310eea17dc13586308e8f17dc2f8810e8e7b0dfc65988d485a31f5c3ef8cb305a11cde1c181ae8e6b160c82e472f9dde2772395c5470a862dd2394caf912f20adc39446d389ca1ec21eac6d31e850f361ea83cc873f0f541cf400b87aa002a136c26d05f51ca635e8ab903be284c0ec8a3119ce1c1457d47219d6e2f4238dc2470129171620f85c50e711bb64bc82b71571133e2678aea8dcf147c5a646dd857a0d7236ac77901d2340235ecaf508da25e203dc34500f50b3e3ad8ebb0d79095e16782568d7b0f541c5852b0cde06bc6f9813d006a27ba35dc2bd0676268230fc2590c3d0ba60ad8f1a83df06fc0f241818a520ecc0f782e91f2105461ea862b00ae3b7448f8801027a05443988181024e41d43ab46b18ec620241e98c7f0cbe05cc39543ff8b8a0ffa34cc6870e550ffe78c83ff0d2b01ac04846778cee19b40874693867201ea162c2c504d51a361be817d0a9a18da333c3c10cfe1be2325c47710410cde37584710abe024419b84ba8abb0e6406781bc81af15740ab81cc818f031c06b802886d7169c2d2836a8c8b13fc220461d8ab611c41e381570dd607346e683378982137c19b460f874200920acc479030a056480d45e786fe08ba080c105020200a21eac3d510f2116c43545e586420c6a280c51d0a021e9a2dac5fb0e9116c65df85d486933aec3ad866f06923b0a224c55508910f663278ee087ab0f540eb83d884e318b413843d9902e0adc1ec44898af6189427f84071eb511361958e5887b3217c0ec83d487af18a424443d590820f6437e888b07b21c2c42f886b0b6216d44ee88110f4a0ab41eb83d50aa62034397844d01ea0f64383870b0bca06fc0d4800103c61b3c2f388f511ba096400d89388bcf355400e885510962144766885a8bcb114c43545b59076077440b45b386fe23521ecc8830b66217c44183d9056e205a1ecc19f07b20f5c0ee883b0a5621ac2a88e4c8b671c1444581df19ce20ea2d8c11710d516ae33283ab02fa05aa2d0c7631eb1167e1c68f7a8b3306cc6d2816c8b2f1f9c72f4595847a07322c7c45d15cd16363ee82b88b0f0ef4723457b8a6a247c761814d10022e5c83b45798bde043a2b4c32b064e2a2a2b0ca9706462af229fc5310dc514e618d865f0dcd14861e8807a8a2b128424e8e208a1f0f1477c450382120a3a25ace211c4a127471143198b561794087400380060c62142c0030509037e00180de895f000c2bd44ab8006179a072c00301c90f6e00183da812f000c04b401580060052249c0030969123600184aa890f000c24344058006101223ec0030c39) (ReplayFast.packedGroup 6 0x2b3a17ec707117a17dc2f885d50c0e0bf2466c34f02c20d3217ec1d705fa2276099828e85fb233409c82fd1139233609a828e917b0e6c77280a903ae04cc18a846303010fe61fc86c08fa7118c3e9489d827210340748acf14523ad456141819562282c5678a2903022a7a440c96f12fa260444e896a90fb118c23389708ef709641de877a90bb0adc4b8485588a6119c4ba4113956228a4505811306fa08b20aaca09156e0554545484794fa0a8455b47d395620acc52246c18b860a3a35fc4290b7e108215cc2b90b1a3e8c1998abc8cdf29d435f8a8288ab02c451e82b314e910e60068118838300b414740b98dfa02b205bc0b7110629d205bc2a1054625ba058c2a1053a290a056c313038210e405680b114c207844b984db016d02c60e08439015a07840ef80b11312119c4b040b3908e046c14081d7143e31fc45f89dd110102c605c80b30162280205cc9610172259a056c439015a11540ec8a2a88ab1c1456e8ce7016f077c50640ad887207843378455087207840ef86c1015a280c4ca8960815b02b405b46c18d821c1450d46c1815a21f222ac43903c21154337c3c903b21f4c056896288ab10e422a8ce707ca1fe46a581df0a42281222ac1e108721c144c080ad03be286a05bc55307161eac4c48e190ff2200405b884d1d6e20143988c7f117e2774440866e88732b6c0f0897f08aa2b9a0e0c1c10871149e1568a6c88732b6c2298ae683830704189cad708a62b8a0e0c63706261b4446681c10a4e1c0456c88dd11720774506852b0a122a3c21c86c08bcf04f4005452783ba2834550837f0e022b6411787910f3d07061898637119a179c0e085268d7f0cc4538466985422152293c1d708a628b20e0c8cd03821c041d2852706fe37cc15687f914d60acc75b85091476296419d8a631ea215444ec41c18e0207740e083a50a4e0dfc6f9880110060a8415987310f4a280c5418a3d035a0f2c284814d06421afc53841c1874a0dfc3688df300021fe44018ecd1d6e1e941e58321062a03a40e081c702e6153442f874a8bcf0c4c31b88cd0a4e0dfc6f9880110061cc43d282a10bce19a442ac1d7144119a60eb8a2519a20ab41948f9b143e28741c9820503ba3cec4e189fc8bcf200c3d282a110021cc41bf82ad056616cc19085e714e6295c3348a3d006e280c42a8a71035a02a4102814d10b9179e40187a5117a1c042f348bd86fe200c3d285b310021cc40ee825911a21a5c1958561140e22f452048d184b20dfc40187a50b66200439888d1035e02a438085611dae2942468c701142d233640582b710f9220e15b89688e3f0adc4b345b98b72262231bc88315650c4e31b831316022b0415b81dd13010c4e31b831315fe077438f81d3146d1c7e4bf86b3822e2b9a189c63703520c4c3598abb0fa625bc08b8ab48d67237c189c6370626077455d43138c6e0c4c0ee8ad68627073c156837f1be61fe415086b303ba28cc1898aa88d6723341f281dd146519a60ee8a808c6f18dc3348b0115822b7450d8b070f561acc05687f914de260475b82a1150e075c51c83a5062a03a438f8ae88cd318dc3348abf15fe0adc4bf82ad14da23440eb8a3691a30a846b48a848cd319a446f88d11565237e405837f056e37cc3fc8805192625d2334c669157628243d587f907ca235e0eb8a268cd319a456b82ad14c2235c46ec1d71455235e1508d6914f119a61bf8df3055a1fe41508805192619a4466c8cd03ae042418a8a68919b075c540466987ca28b2224c173089118de31b866915ae2acc0eb880b856e25ca334c6370cd22c0456082b703ae2602334c66911ae23441d382b7055a25844b6896705420acc4c481c912d225940548f05101519a631b866903ae2bfa334c6370cd2075c50a46698cd2075c554466991ba1eac40187a5119a262405486b30cd20a840eb8a6913ca3c1454048cd919a23760eb8aba919b00dc80b46378c6e233246dcac111b30adc4c048d7957e0adc4bf48d192de02b450446378c6e2342469cb07173e2ab2468ca27147227f451b83a70d6626240e48a1f05420acc0548f9b14423c1450e46378c6e23445578a0719ce2ab2468c8d1160e2afc50c8181054202a405c8a8514da096476b82b314a52346468845315d123461898ab514121cbe14189dc8c6f18dc1d9872f140e2a8c54e8aad151234fc4ee472f8aa61cbc55f8a1915320df4467c32313651cbe1898a8b156a1cbc6a543138a4e0dfc18946379582286c58386370fc60722466cadb15662b745068aa1116e28aa189c93b1b3505fe189817e91971f5c1a88cbc8a6f14dc3278c8a82d70eac332816a9193097c01446dd867a1b720dec31d03791af60ed86bc918f0cec46048c5878e0a2a13bc27705b21b8a461c3c7183d22f62dc81ae9177020409c48b9855a298245bc37f06e724ec3d541bb83760dcc21c41519dba1fe475b8c7f02a222fa45acab508aa25ba00eca01003a296a459cab511630ab453148af8786307a29cc33f0a7122b61568a1e91570ab450445e794da29ac2f38a5a9153060455145fd82f20a3c13090530d12181a0b0c3bd1ef5033e1cc80cf1dca17f41cc8259019e09ea0adc16102b6229e081810700512296083828e880b0a3c08181070809228e1a0808b1a1922866628b54913f2da47558b788027063c0c3801300510b3616687a6912f)) (q (ReplayFast.packedGroup 6 0x147c28c8a109207147428f8b149203147c28c8b108dcf147437348ff91120a8443148fd96160bfc58a48fb93fa287c3de8a3690c7116c55a40ef90c62d2a02bc51f075e151c7328e710ace015c07787d71d761ef416748f588b611a45b748f188da116c4cb45e780ae179c0d648ef8b96020c21148ed8d120b5a3b5c76b14e923a631290248ecb162c3b242178b0a085c3df421f849610ec10f43ff87fe377c37548e585362802471c20d1e9523863eb8ebb10d507ce26581f291bf131450848bd88b622f246ecaab0afa2a92417cebb105d23461788a9c917b096c43f81d5156922e62628af2916b130c24448a98c16170c25b4105820a324243fc2a1111121f6309815d028e40d2431c4cb142521560e78a0e908b122457c483f88b62b92418c45b141d208e1568a6a90170ab450047ef8306184a3e9c3c70d0e063440347c78c9211d40ae86b7206908ee29a823a83e719840f947b78656296a3b5c2ad14ad05161de83410cea3c0c6f7831b0b0e35fc1358103020e05142e78029010a09423acc3af0f6d139e27387479eb610bc2218c670fcd1d060788057059d095e404880504ad08c61188e628e671c7c6de42319cde08c46df471f881e10546dc4439801e10e238ec087010200a2080c14b02020732065c0cb0e391b8e1a1876b026e1f1a137c39b0c9e31f417a800104dd11462288beb053a2eb2352c35f0cb902ce059839b003a034c2fd8ee50d4a1c243718aba8d4b02cc38f801d0736034c2fd8ee50d4a2b8c5408d5f101e1d9c0ea8f5914651c7e71e86a58e3e1a94580471f803a02cc1cd80d30bf63b94371c2a115011aee0818f208cc70f6c22145f186720af47bf85d70b7a0b5a292c3970c9e31f416a8503090b40a47c5826a816712140ea80b2890b29a451980b30e1202cc2f886bb0dc600740ed8aa9142a2e7c1f28af50eb21fbc57184850c9e313c38f448595fa198c20d80e9070e2bb42928fc5035a02a43998a4f065a1212399c6a30e3f116456446a3811604e22f8c6bb01661a8c2f88b01076e2a5455483810f321c2457e46e38d462c02294c339057a0e443278c7d10ea320c814813f18c214a414746bb81661a8c2f88b01164e0aa4527462f8a760ac419d862f0b1a3eda352c6ff15751a8e37f80b28d3b1a741b7469f8c9e313a34ec53b0c9e0594728466f821205e46f7850304c23bea334c53b1f6e20c43268605092518c67f187168b1b0f14326863086030c04399858c81fb157c2f785f50c5e124c13586df01f918de218802881bf037c2f785f5104612ac31e864a81bf14ec7db85db1062193430280de8c633d040d8c6ef0bda06c2317c5ef0bea06c2310c5f5106117c614d8a8084ef1dfc3a0825504ed166e36f86e88b1b0e0c68a4529820600a213bc39b04ed143e12c83c507360c5409981070b2609ec1ea826b0a1d13e61988e5689170e2c3178d9519c1119e3b0857688ab12ac325445185660a845cc444f88de131c13841f78d4a128434f41f583ea07dc3c9444b8c560e14228443393fa05f450343f988de122a1fbc46f09f217821f5c2a1053629720b7c3bd068205bc6b64329940e0ca44ff411382262b020fec1fd15810f761c5859a86270ca455542fd94a60ca455642c999063ec2134ca03040b016c5074201840a3b5c422844b07b904ae1fc83f68173355451a401d803a0c4a059cabb055a29a2056c3c31edd00860d886f8803b02b438580ad004200740598a5d053629d2059c8b9003a0ab452b8453107d007631b8707003900d61918a06803b00740ee80b6803b1bf445c80b703ae22b415682b314d628045378a3b006a00746aa86bb14b100d61be879d0f3e3adc402875b0a520fac09581af006a02ca05bc2ad0e3d008605b802108a902de0568707004202dc53c82a1156502de01080ad017202dc56081fd144e075c45a41fd94ea044e02d8ab4816f044c0ee80b6822702dc08981fd01160804334421185422882100c20106420a843e3866e8403154c1508a0306fa26ca0fec2a1150d011e159896480430084023802110a9070634e896e808f202c559402183ae077405686fd00422acc56e8a0d14562b442a7837d1ad226cc550832b0e0e2b62010c0ad0172044c38385310ad615c40e082fd0bee09640f181a3078600841cd86cf008e175c4668f6b0b1616242de86bf0b7e0a5465681cb0216043425e831b08660b24431864f0401011e12c81a3078600841cd86cf0b96011c2f8874703fa35741ea8621042200b4134800f0c61084621084b701122e1c2ca404784b2113c772804704210bf60f183c3034609641cd86cf083e10a403386e309322334351878704fa1b7c43f849508ce25bc4c08961023a163417e46e3878609641cd80891e5a1b8c01687471aba18c2371c25904223b920e0c571015a02e4089870703ae1b8c0e0477b814204e2371c39b0ef6114c3718d63051e28b45748ae5154603a45de46e3884200b41cd8ee5015204cc18a8a2d156a283c4548ae88bef0e6c2fb85a70dc51dee09a813701163b943d7828e8383070405642fd8a5216720e0c39b083e10a409a813703823b92089c11308c6060655882a114ed044e43e85710e0e0bf40c085bb1ac6075c089418185fa075c383877b015204cc09b83150d8210340c0477b8fa600041cd825904ea081c08983150ef6229a089c4630226) (ReplayFast.packedGroup 6 0x1c5c38c853b072e0f0c08f864f05aa0f642d18c8a823f158c38b80910e320e5c1e184ed05ce047c0e788af02f60f8415e859a823f02442af8397078607b40af80591c8a4024110851b023d168e1b482c104d60a322cfc69b1b8a09aa2c7c5cb04a1146e7bf8bce88cb116c58e44538a0a110a08fcf81023e25921f0c35f201232221eecf810336165a1dac3d10f7d015602a834583aa096a171c8950fa909be15a82a912cd099e08483c30a06098e1458ef71dea170c0b3425d87da319a126c25907263fca02ac56300aa1c620acc825051501562b1871702b20154165800b1186090e55c82ad14cd05ee29d8fb70c9a18f4135850282ef01b41ff416381ce0bec17b82390486090421341598596002c2b1820f01be1c5a094c45b15d1031e12f8ee880ab0b2c00585630dda083c02a81ec81772bbc50b405788e231ea02ac3c302b2057c11e8c7101ad005e0be8e2e801722f4444805511fe005c38183450a82096c08d8709018e0ed415e81db121a015c23f8129075e002c48785410ace0e3422d846501761ac436e8a0e81772b7445a8a1a80af243424d80bb02c60e3402b86b1106a1b7446f4057910e286c45c805682c72c1c7ba88348177150451b8a3913fa28bc05d8b1a818f076c48680c70252234c12682e309861224232825c8253243451b8a3913fa119441a88b51455031e0948611098a1f541268805163628e200bc8ff00aa222445e80c704c6005a005c7d50fae3adc133875b038a18d44438a1b160e05ec0bb800a802f158c3878339057a0e3424d81630c9e31f417a85ad05ae09bc00b860107c21644345426f86720af41da826e82c7126c12d81db02c60b9c1ee87d50867184410c8a1087bb0ce415e83b51d6e099c445416383b6058a0dcc8510371098e06388ff00aa222445e86ff04b60f74229890d04c610cc7ed8c2088670ebc2a087d51d6e146c0e24263917a015447f80c70dfe22241ee890d04b6114c2c784331e3e098a219c88900aa23fc06388bd0dfe096c1ee84530b1e11fc1d78f5915ca283c57388670865163e1d7849b05ce2d1c732851b82e621c21eec1db04b505ae51b835d13f9031e45e888900aa23fc0b580c6825304a451740c7818e076c0b182e30a3e09342658aab173e2c12126c3af0a82159c73287d502fa201458d8aae82c728d451c89fd09962462063c49b032a158c47881631d6e1f5430881290c260934171846504ba142c06383dd0a3a3f6c236897c849b126c10c846d1e7105ae12d88ff00aa222445e86ff02d6146c2cf83af049a11fc0ed858f02fa39942658c20849b076c126459f88ca28aa0b5c8ff00aa222445e81db08a60ebc126847f0b1e15dc0be8eb70faa098c27a851d0aca05ac581458f90ae2aac5568a070867132c28e87c0849b126c173824d168e39943eb843302fa3aec46e8aac88a7076c51a8903146e27f47ed87d70eb63aec09388fb0152247449043dd8b1e25fa131c5411fb6159c58188b5142d0936308854109360b9c2b3851d15e1058e2bb85a312d9005e3678c7d0c9e17bc43a88711f2e005c13180010b3d031e36380c702be058c1c68c7d0c9e0b541e885ef05f2086c126849509de214c47742eb855a2992171ca1b173e281a12ecaa1173e2b72094caa5173e2bca065ca9d055a296a02ac889117a23fc02a812908ca032c5188ad50d7a116c12e8b43185224ac175880884bb116c12d811b0e060b8c12e8c271282015a175c791184d0b8e35e8b42819728c4065845315c1032e12d81db15aa1bfc1ec80cb120e116c41a8c288253222402a829b025109762b184c3108a1d5a094c45b17b9015647f892704b6222410781db0fba015428e81290986116c12e84710a6a0b8c507425d8a8e0bac12e8a0e85d72d046738c2485c71e341ee880884bb02ec3c641298a3a0ebc2a38e710ace03d44544055841e076c0948055121e032e38483d90f09015610781db0252225c07a8909041e034c00081db075e151c36787091dc20f642fd801b0dc6015432682e3120e3fd406583630ace399417587d502e62014707825d10f104a634f80f511ca243c261820f0e1204a43c28a0f101211c4327851f0eb640d40a681ad070e298a472c69f01ea2392484cc2d12322d12472c8e50a3e0a6c59148e5906a0a6c5f048a98faa20143c6c92b15d11a7e10783af0a8e071c3b3880f112e243c094c20f0e121e1434f892b02511e163c2805b0f19225e2a383af038e1d9c40789091ce2147c483892b0d3e11a459e47dd841e076c08d87030ab6225c00088e5115203d449684c30fba1e12496ca0f10ce015a454c8e50a3a156c381820f075e39c4261892d0fbb11c429a87dd115124b61d7851d12592396107855b0dfe0ebc47284710a6a1f7445484c3125e2422454c4710ab620e425588a907bd24264848e7091cb1bfc3818932912f24d410787030dfe225c29a8471127203d44728469103e2b0a49cc51d075e151c0e38e710ec6130c1ee88e4926b1bfc14d845b17bd225e1d78b470536225c73880f514c524ce5a383af125a24be07a8ae6925b39c4494c45b0f09249e45e891a9247207c4fe4921853a287248ec3430401246e22d8a2c9233147c41a491388b62c3a488c2ff16bd1f061c585471ce239942b387c10bcd243e573805b160d243628e89098a3e2862483c51f0a322d2402d8b40920b))) (q (q (ReplayFast.packedGroup 6 0x886110823908362bca11cc901113e2dea110c5190442106c738823187562aba110c8410ada1f54171880504423f447758b6c84433bac5bf42158116163c0cbcf27032d00b62b1870f005a02f62bf85810c4100b6165800b0ac61c5c12d83d109e21c3c29d802d017a0852016c3d1076e00b210acc8b0dbe22742214193800e01565258f670ada1f5440280551c022952016cfa71dee064c10d802d084604d409b828b08861414412402d87e200b40cbcead0c0d064e0668087088612bc211410d9f5a32241b4886d0515042e13583de815b0adc51340ab878a0af43bc8e5d0562231c12f80151c3501ee3df819b0b0901be4888b5280ab2d6c4508b60800f015400382cb001602ac457807b0346096432483c30ac602b4085810d00de064c0f683e9091901be086810b03da0fa4256405980fe01ba017c2b305522972003c20f00aa016436180ab04b60b2c0058109005e024402a828702ee0164362841f067a192443e8b87000e073c206813901520fb2017c25b0ac6075438a800780aa01641a3833d06420b2c00580ab04b60a1c0e781d50212192434b83c3037e068c14086d70d9e0e5c63e86fb0d8a124c361816320121f44110837504723b240a6800700de02042348a450b2e15940948a0b0b3a2ac2003c11b08fe2e1c212840d148a00bc11885750fd240b422d800680b30b2c00580550156096c14381cf03aa042432483c30ac608541318267090a024402c874f032e0f0c3248109042a14d4149802908ea057424b429385261df4471826b0dde33b20cbc2cb00160a2c1ad81971f4a0bdc3748b87029a1efc0268465062e2f5c0d6875b0fae159c26187b0890b098c0ea871484cf042415e87ef18d2099c014426387861924084821503461b3c1cb8c7d0df60b54249900904c60dd412f802900fe1df42428f26850f138402b828689270afc3e340ab8156083a242c5c904a1085610a828a87db2b344c48a0a87c3059c146435f884604dc0cd42e7a0060942143c109078630640c5818501ae099e1ed80c6849f0214127419786d20d6c0cb421586d20d6c64141979efe1ff2055c0550596002c2b1825b03aa02ac2b7833d057a22bc38a83970a7618c4337859a815702ac165800b04b60424133809100aa1bec45781cf078609741f68c5705160da41ad82fb01ce3f0c020813881570b2c00582670bb6096c0848091039e01542b18215068e02ac35586b50b92173c249810f058210f4410835f032e3ec414982f681570d1c0848091050e02ac375826b0c7210f416386c9032e0a4c1734287868e271c274804101cd0856165800b04b604241338091115e073c02a83c305160d6c10a83690d861ad46418c88842b0b2c00583c304b604241338091039e015445781d5042a0d7c0bb874f00b2039c1438fb30ac613ac2628ab1068b0ab452f4287884604dc145871d03360d6c7b889de842b176c04883c3087a1f940c581850c0a09ac11086470429099e2b1825b03aa1c5429d86310bea0b2c00580550c860e5c45781cf02120f0c804834504ce121419086c5068e1b0c20f84cf039a141c44d83e1098a0a1c56344cf86be039c10d82fa890b0b2c005825b0ac6075438a853b068a099c1e186310bea042480485ef00aa190c1cb88af039e166c4798c8302d2121427584930d9240a428144c59ef2132426744938d561724163810e890b174c0458422868b0b2c00583c30ac6096c0ea87150d9e068c1cb853b0c6217d4084900906ea097c2f78055039e10f460c867701ae059c28886c50d82403c1a243e19ef2282c5588027159d0d160668440863b234456042e7868e016404884eb0d6e017c6864287898a13245624159848a0562131c21b02b10906145822106d2320a110c8c90515084e1b4875083970da4471816683130e1c28f81ac82f70ac47aa828e82eb172c2e8810e82c7098c147414b88b62b9a08ac26b08e6167a02ac055041d01661b488c480ab158c1a282cb0016058c08480550396184c0f6815f04790156165800b0ac60d1438b80550936058c08683ff0216042408a871900b218bc2af839700ba0f0c0d184ed039607b40af8175063a1654209836f02960a1c23d86eb0d222efc0bd821305f505ee24d82e70ac613b42828ea082c70b2c0058563068a1c6438b853b02f63edc2fa8163090a0a3a0b1c18902c5084e12084270425058e2b183450e321c5c02c853b0596002c0d183c3072e015424d862f012240240bd8fb70ac60d7c276817708d2116c0b18ac2822b0b2c0058563068a1c6438b8059072e017402a849b0786068c08a80910212042c08681ed02be05d4256836f0c9e141414384ed05ce3a8208ac1cb0596002c2b183450e321c5c1cb83c3201205ec17b81150a4a226208ac05509360b2c0058563068a1c6438b80590c5e0f0c804835f022a06260e7825a82f7193431e826b051d04561cb81ed01ce27140bd40598ac60d1438b855f0e320e5c02e81a30596002c08a8059069a233413082870cd217d42494059821a042c08481ed02be016404e84130441047e29d82bd0b1a322a08ac2cb0016158c1a287170abe1c641cb805d00aa126c0d1809102ee047c1a69001119a3b3415e818303121bac12f826100521814334813b022a03f427682e707c2165c17d8041084a3de45c282ad17550f8602184251ef23684522411f8ac6) (ReplayFast.packedGroup 6 0xe1c5b1407b80f604dc3df40ab88ca013405587d70ace151c2a18b5a81571d6c4178fea813b00b41318f3d021501a602e870f18fa193c2f7800100aa14dc64182f706ea057412f8029020e01fc68d405580020da48048103020e04cc34e40139252004c12d80070596002c07383c500aa0af4034862f0562231c19d869b02e23754630807d015501a602a82bd04b6158c00984ed000e01a438c838d03b60f442f88b47021a1f5c75d886b1f0204dc0cd845305e901a602a825b0596002c07383c50ac6004c02e8007072e1bfc05e811f03ce06c40d0815f01a2242c0b0821b05da097c2468107100e37ac09c405584b60b2c00580e7078a004c0038563032a01a404e871907a20154051c20d049609242d3813502b10156003801304b60b2c00580e70ac60654034809d0e32076c5a3810d0fae1d6c1e8838d078a01742d1805501d2041c09a81330b2609441ba8c530072028c3c48f4f1c3605340958e7106a20eac0d68a068257001c0b540558596002c07383c504b601a42d180070026158c0ca809d0e32076c5a3810d0fae0f441c6828f0c0a3bfc17385d50d4602a402a812b142e281c5088303142504ae3ad835d1f8a29b2086c4330e56159a04ec3c5072e1bfc05e81e70342057c068840504d61dd412f80a3013a1a8c095805880d3001c12d82cb0016039c2b18013021a1c640ed83d1071a13b40bd857f00d204d481d8fff02d101a600980e70ac60b2c005800704b6043438c838d03b60f440bd83c5051e0a2c37a83690a3601a20bdc0070596002c1e2856309da168c3fe86251d26175c0bd81699f0205a20bdc25b026e31e41ee8192821b017429d86ff017a079c1a680d103420e5c1e285a319160dd431e825f04d6229404e40e78ac61c5c1e8825b03b60b2c00583b70026001c08681870562231c0bd817101ce3d1c6a88874830f0af41c6887102e2322209dc17118b504362b1870f017a096c165800b030e06bc09d81350116043209dc1af030e001c009868f0ac61c3c05e871707a2096c0ed82cb00160edc1c68b7d02763d74147828d01d204cc1b484430a0a0bdc47a814d120a159c73887d705c60d441d9875b08ae06b459e413b817a14ec10a858f0bda043c09d82c1111a0b2417b41af830e004c2b1871707a2096c0ed800704a2022c47a8905000e2df42b387d51d6e0f9457d8577155d061e2b1825b0596002c00984ed030e17747d3828f020e04d475141878026158c38b83d104b613b411c8a4b0a32116c3f6410d9eba0a3a02acebb0eb623f40938a368027158c02e825b0596002c00980df0e320e341e8810d10c21a641858187031e01540b0410d8596002c009856301be1c6401683d104b6076c1c6855b000e04340d784f1044217542d28f7f18de0afc41d8c8d1e6a0f6c3f94221805a076c1c6855b01be093c128813500fe04dc82880c7082600a423c84b7097220ec70d41af821a0b2c00580130ac6037c38c825b07a20f1404582510ba2168c08682cb0016096c2b1805d0026037c38c83d1011609442e8802d03b62d1c1c6855b078a08842c8867d08ee115439a862504ce06bc25d4267821a0b2c005825b0ac6017400980df0e320f4404582510ba20f141c6802d0442164422a86250cfa0f7c39a847703b62d1c20b886f035f110c0b980a904ce151c732856706a20eac3eb875b1d7606bc36d8b3084cf001c4898007131228da110c65301f623e46b282f4821b0b2c00580130ac6037c38c83d104b6076c003810d09e2177411c8169968e28742a388e10acd043608685810ac60b2c005801301be1c641e8825b03b60e340b48f7f18de00e415f8c8d0cc505a6086825b0596002c009856301be1c641e881db000e01a415f8221088614142d682f9029a05a40438b470ac61c641da813908ca03a450e85471ce2232c2b34221826e0f6c1f9842280d3096c2c185630e32076c5a383d1071a001c47c814d00d21ba422180a9026e0ed423281ab0eb61d7c3eb88030ace151c03740698c4a16bc2c2806908c90436165800b000e158c00980df0e320e341e2825b03b60f44086802d0ab62f3c13183df04d611dc25d822109e1098e1e286ef0cfa0f82110c2cb0016001c1c683c507a204342ad80df07be180c1358eff058211dc22a84bb0982189420c8443076a1d440c9c465029a01a648f8a52805b181434183de8027158c38780bd0e2e0f4412d82cb001600b400980690bfa23b409a85d504a101a61e8806880270af429d83d1076e01a410a88ed118e1aec2f6801280d30af405e853b071a166c645863d05ae1a24756810e80ab0f6c039402d805a158c38780bd0a760b2c005819300aa0e242ea8f5d0b7e0a3c80784bd00d2110202ac2cb0016158c38b825b03b60f44016819300aa1c3c29d838d000e093c110813500fe04dc06384430882104c28282f710760a3c77e8e828443158c38b83d104a1015612d80070bba08e402a41938ac61c3c05e853b0e2e0f4412d81db0596002c00381930116163c10a85ed0276043c325865f18da08820c9c02d0ac61c3c05e871707a2096c0ed82cb00160edc1c68007021a064c13184bd20220d7c2c2426387e2175c11cc7bf026e0f72016c25b0ac613c438780bd0a761c5c1e881db0596002c02e8007005a022c2c782150bda121c09d810f05821ee400084a908fa1a0432f877b01d2)) (q (ReplayFast.packedGroup 6 0x3d6c21888bb025d031e2a0814d018e0baa0fec5b5003907e605788628207387c1628102818f146406383b883d731ac26f82e90e3a1dcc09740bf815e02fa0e5c563015e1c620d8c0af1d7106be81080af8dfe02ba0d6cfdb107d02be38180ab04b600740ed80af0326052c234845b15862b94507881f01862b7a0c9c45b15c1060e0c683d110bd05ee04b8d62824709641c78f070002210a07ec7211eb102be22d819281230244055c007031102460e780fd0156042c048845b15bd024605580df10fe1404418810901220b2c24d845b15ca039c09186a5154619c41d08ac302f602ba091c145020b0acc5244101854229f206fc1cf01be03f60ea886281bf02ac4188325025102ae0e780ab0296006e37d801b099620fa00dc01d0dfe0b2c06f8a09157a147c1c1821901861f5c3ec8ab70eb61dfc39687371fb202a40a6801b14ea03f42b08a9d0cca23a4350401b8152007437f8abd053a290c1f585fb04f23b8400d81ff0c4a370454e401b820a0f1c2af85fb1a5e006c0918369030611d408040df803a05fc28f82190fae1f7c3ad877f0f4a1cdc7ec8ce1006e02a40a680df035903f607e844281bf04241e3849b0ac60acc1568f6f14b628ec53286a301fa13bc06f41ad86f200741508a83066205bc156835314ae17ec13c82d91dc105fe15082ad14062804070c0d30bf60e6c77240ab839e07543c7814b0596007429d80ab1582286c0bf84c3099222e40708ace82ff007410c87d70fbe1d6c3d28ce1006e2bcc5578d4f14de0a5c1528a870cde2952055c01d0a760b2c24d817f098613240558f771562038632080e0815702ac43f810908b62a8c18a88b082ff05fc504851f043220d43ea8a75100a042418e83150cde017602e8a5c82ff02ac1d3817f021206b450382ad062a28020bfc3a702fe06b628f87f681c31f9c33880cd01c2123a0d5c19d0d96095a0cdc1fd144d064e572850115cd062622d8a90830f0f943ea417f8542280a0bec4cb142d05ee1c187d70cd61f7a08ac3a3022905be1c1851f022905ae37784ba82d3151c1d284f8821b0dfc08641658456085a0b1c52307f105862a584a682bf160c0b7401d841e00720acc83309a5002e165800a82a30f1436a413d8b320022095c8291fb1049630c8150823f0b5435f85d7085104562a084cb0619043628e860c8217182430840b585760c9c187409d8faa3adc63f87d70eb6147c1c381891f8a02d409e8eb7033e1b341d981f5013901f6191807c82070f0418f40e78d4e094c37540df888e3c6a063c7c3122d030e670875b0fae134427b827081570bc43ae8036814f0aec193830081471fe44008eb70e62071475b86cb033e071c0fa85e6813b116c63f839f117d0216031812480fb05f41b24013855a0aa44d1400780260b2c005800700fa0134107407d8ac6021403e8714810b004c165800b000e096400d820e800f001c2b181eb00fb004c16585210015013636883c512620e4c026800104e501360698059049a01340144013802601f203fc3b30461004e03f80130e0601cc003891b0252052c1f382fe80ff004c384807d90c601ee156807388b6298a034c06914760acc52e4069855a01761548a4280ab22b4513402d874a0eac54e4013841e096c00989150ac6017400382cb0016079c0168055057a0f441db838d00d20ac4463877911c605fc037c1070b2501a615e83b7071a01647d282d70dde19fc3428c6107b601cc014888f01f501562b182cb0016096c0098007122a079c01682bd07a20edc3878537056214a4463402d8ac6001c12d8013122a079c1e882cb00160edc1c68059005a130c03483ef032a015430986ff0e3a1d1c214813305160a3c1b48f7f022901a61e883b7071a11c403488390139016612f81030862030c053404d820e4022016c25b0026245400382cb0016158c0f3838d076e0f4401681950c26015402680590146045202cc6bb114a0f6c0148165010a082a026c563000e096c009891503ce0b2c005838d076e0f44016819500aa1bfc026865100b213bc2ee8495029a08e4055405980260134328857f000e00b412d82cb0016158c48a81e7071a0edc1e8819500aa01ec37f861300de01642d28c6f08860534054807d00fe13d428e851f0dce2cc42d58b5080ff159c3ea87d71d6e1d6c0d5807f08b62cba03fc577142501f648180e71ed101ee2a0872a80df04d4040824080b3158c003891503ce0f44165800b076e0e3421183b5207602ac09c828b029a084a026c563000e096c009891503ce0b2c005838d076e0f44016819500aa1bfc309811500b213bc2ee807d000e0b2c0058563122a079c1db8625009a3e0409a813704ba110a026c31708ca01342b387d50fae3adc75d806f1d862f242bb8ba880b31aec38e807b00b201f62d187fc80f7175c5e785890bfe13ea02cc4291e9a168c14682f30ea2098462b844280ab184c02e870f0c9e015429b8c8305ee0bd400082ef04be00a4083816300b100b62b1800704b6004c48a81e707a20b2c00583b7071a0174034807b00fa028c01680df0ba901f601683b7071a093c128813500fe04dc03e80c706de00a40fc81ca81bf00b41db8c4f0c7e09ac1f0407b8596002c2b1800704b6004c48a81e7071a0edc1e8806901be14d404e8651189e3c542ee814d00f602aa073cebb0eb6240c47e882f035a) (ReplayFast.packedGroup 6 0xc6a3802509860342001c0030295002e05588308007009c384802504b60074494800b000600d4039845b08d22b0a039c53b189e022c42c80af0bd900d612d800b003a03840138003004a24a40398391076e130c01a82a91dbd00d616a80590d9e31ac627811f0c761c740d2813f028203ec43d8e9a8007096c01280350326147c005801d01c2046c140849b099602440018e3b146a02740d640358156009412d801d001603845008381004e030c01a81af02dd00d60be80ef018602ec5038a1705760d5419384d51012044c50540038006132c582402790c601ec095402584b6024c05c80e7004a147c01a80cb0a8a147c2b387d70eb6338475d801d000605a40d887a71966037c0138ab7157208ec55e4035804a147c07380b90126096c01a80cb81960eb43fb40cb83aa289201ac0250a3e039c2a285670fae1d6c7ec814d19c21f7c3d287d5100a024c12d80351d560bc401b8abd156e064455c40358016007407080ca804b02e412d816f04b6024c05c80e7022a151401a83ad015628640128a08806b15140558b3116560e9c012c03500490456055816f02fe2822073c25b012602e409483830a3e000c5578a3915d207542a18ac10fc6183a05cc0e7022a02e40e541158a8e147c0c385668173096c0738093003a002c07080ab140e28041c0817f14120edc3cc813c8127096c0738545022a147c1c185670faa0f9405c81e503aa024c51b41e580161f541f280030362037c1df8ab905a22be20d8ca2705a228da05cc00b04b6039c2a281150a3e159c3ea83e5003a038405c87090016000c02a80df077e090a05cc25b01ce151408a851f0ace1f543eb875b19c23f641f2814d100a02e40ea801d145e28d40d88a3118d623d20d8c6611dd628b205cc00b04b6039c2a281150a3e159c3ea83e50fbe1e9400180b901be0efc55c874b004d02e605c8a26822b096c08a81b102dd073e0698f0682df02ac0b741b18362039c0e5c54501560f943ea890d0acd04560d880e70156243408a41b18016096c00e80e101ce02ac50081cb14260efc0d841cb8156002c00e80e1140202440d8c9fd02fe28240d7cb27055227fa0bfc0ab00160074070880a82df07544fe4169957e2ab41918026822b0454504415b8d9e17ec0f281a3077a09641c78f0706ea0364161823d0f2904f63848a16825702ac75c41298156030a08ac3a70fed044e3bf8c6b05b6313a086c6b3146d042e1de839904b21e6c06d8f0704ea09ec01980490516087441e884905120cfc3b440ab88da02aa057c5e31d5902ae11280ab08b6073c51640ab81ce02ac057810d029502be055822500f7007400580e100f502ae11281db10c5016e1518980801722f448d88890156039c005805b015e2a42055c0ab01ce042c089805b0a3e002c00e8ae112562a44234880915861d6c09541138006243c1d7851f03e6016c00182a115ca1c24089410b8016016c4958a9115be04065f38ce081cf000c09440ab81ce02ac10240e78156030e0018a1a815702ac15081db0006044a055c0c301561172061c963015711b44b480ab0a8e0ebc20e880f0ece06e40e340af8a3a0e1430640ab8006260203ec8130975000e00180aa80370f14368853d022a030a001c07d003602bc09e8101003a02440018d4708b6157c0d186d115c22b7c07385eb09c213fa001c003106102be43f80ae8203000c0d840af800602bc2b181ed000602bc504807d0abe006c00e8091157219cc23086fb157e351c55b82d309c2207c238818b1125034600e845b09122b7a03ec1af0007096c0e7825b003a006c03e80d10006064a068c07d027a096c00e853d01a207e400d82cb0da221fc1e280590186246c0c98547074a156c33987e505d6181417287f910023adc3cb81c50c360ea40b980e909863a0c25e813910321c74828407d827a1b5c12d801d01a207e41bc801b0a820404085811509ce246c1d2807d055a150412d81f90036296c52f8145099228ec1978024822b0f1429e855d04b2056c145410b90fe07e2080c13d0216150412d801d0a7a07e416586d1022a0f04175810101870e64061855c827b006c37d814a822b0de4517807d1549000e339855b03421b4423885eb09c212dc2178431106e000c09785c31e6e242a061c259109204f205fc42f0955006e00d81cb015e02fc55e8823003a02bc55e839b01a63f2c2fd8ee4817f006c0578abd056e25f200dc1cb017e030c12d81f9022a1e7c3ad81cf0036007422d846910aa2b84561851f025504560e7801b003a00dc69183a3055a045419b8a5b01c229ca08acaa714ce143c53f40c3817e072c16580af04b600740e7811502d20ab450080c314c905a61cd80d30bf63b847728e5b1d4e182c37586170cb216bc13c4115956e030c50440c7855e297205fc0af0ac6079c06381f9017e0454456801d02d2034422d846915c22b0c7ad843103d505a62a388150f461e5c1dc82ea822b072c1ce80bf003a03440fc85fb1dca08440e580bf003a3b8431285fb073a0344485814d03f20cc41bc88150f3e1dfc16e81ff04f1031e0fc80bf0396031c08a88ad017e07e406381cb09961504198801d074a22140bf411586f200741cd80d30bf63b940bf851f02de04541d28a20818f02fc0fc81cb003a0e7448581fd018e22b40e5837902d203a422d839d003a242c06884691586)))) (q (q (q (ReplayFast.packedGroup 6 0x1c040b381ee842f1c04106c70303d507be380800680071c0400380030e0202e6381823880071c042ad80b90fca180c323843d04d619cc38181ef0d92000c10683fa83df173c00141cf9f7211c442741cb8cda1f820e4c2531c56129474f41bd9d3a3a5c71484bd09421bb43858728831716f421f41859c4e3a542508e9881ef013c07b418390ca3a6a0c0c237012505fe1038f3b0871024e049842901c105c623180e082d302cc0034129825214c4003414b8ec218d2001c0b30e2a000c026814a82cf098c0f34165a0760a2a0b1c1db02250506778814106262af20a0c335065a2a7209ec1ad0646079209dc427081a0382078c395037901460288d7081c30384558817f03b205fc514813b01e21b844b8413b8e0a2b3a092ce330ec503c60f0817e81c305fc07086fd003a0a8442e823101e22d9409d8a0b17e20d1447380e102360f245f780ab0b660494159832117ca05ac12e40ab855a1e743cf8eb7015504ee0bf81dd10b903c615680f080af068c2ab86d109ba17ac0c2818b00ae18da078c2b701c205fc07881dd12e103c60bf86fd01e104960bf8815044903c650580f1024a1e7c566852b027626dc4c982590566269409e85b9139d04f60bf8509044904ee0788a2914160df446a834502fe01345468224824b282c3c88acc81e732cc0e440ab8aa20e94055861a81e30adc0bf81d712e10386567885d003a08c45148125033a0df436683a71586324c40486af055a046c1e48eb5029e03cc07882cf159a06040708a5e824b04940bf412b8ae6342431a412583ba282a08fc1d704c50426046809500ce107a037c109040a082c0fc806f0f29042608d81ee81df03bc092404d809a007207fc0ff03960df409e40ff86f20e0c0b140df8166044a060cb9500df1c0c0c181090346212c1e883cf01821bac767806e81831a6c18d403b83c200ea037c3b7051a21cc821403b83b6037c0c9803b10120754060865f07a63bac07f403b80760e3c12c83b700020f5411a80c100de3aec08f813d070a352c0a081cf0be61b6433c862b0255047e3c882348077075406080df046a197c01d820a81bf030437886ef0cea037c0b3806f076e0f3c08f83d11cfd047e5e785a519e2047a06fc33f02ca076c19f81670166030403781d5027605a41b48f990e1e19ec45186a70d561ab40b88251043e197409b849504ce110c06f4169816605e409a82510d561c3a01dc191040a064c01d87bc82cf01bc0b3816903ca05f4199818682d301bc0ea820b046a030432f867503ca076c0c881931966345a0b3c1d504160c840b28b270325059606083b71e061a143bc86ef026a0a3412882490b52059a09dc0c1076e0e3c12c87951df204cc2e08f0704f6048c82541298a6202ca060c3d10b0e414c09483cf018104a61de87f48183414c00e80c102f1047e0be80fb85520812060c0fb00220f6c06081e10166076c0378135023e110c1248e1302ca012c0b482410251047e6f182511c26110a060c1e103aa0ef412c80c104f63dbc04b80e904161c8c0c940fb9f5e0b0c0148059003901be16b806f03c202cc0ea8339077a230407d86ef02763e5c6f5806d0e1e1ab4355811e82771bbc059867b0e1d03ee15e833903aa01bc0f080b318c2216c7cb406f83aa0ce41c68693077a0b5c03785c1051e04d42de813a80df0e3415e82d706720bdc30b8c35042e0ef407d816700de0a2a09dc2bd0d122304128813a823f109408f411d8696195c004811d0ad2382213cc3991b1509c62fa857884cf39cc2078e7884c7098c0ea823884c7098c1e18c1f0409098e15681d503d508de11b85d684c317e47d0425f8bd2111212ecbab05422e4a12dc2fb057a0d3212bc5151ced00861e0802084a7127424f8e30849f28f41508a42849b14c42fb424b80da3a8a120c14d097d08ee238847902d90806315837f0b660d94100879e847307ac15081f88297052c15981ea846b02cc0c4423183ae05fa112c70115950586330816106123baa110c55106c908762958780800f001c089421b8b4e194a10cc57f188d085e1b6803305e5080627987ce83e70abc10240f583f203d4105416f855a08120b5c0d30401052e0b582ad02dd047e20682510f7e047a077c52b0895039e71f82351b55037e077814b01ce037c24581f2842b0d645dd401b809a006a001c00308a102ce00180b28427000c413421180062c4a107c0030eed082e0018a32840b000c53441f980062a020fbc00309ad07ce0018c1a83db000c57641eb80062aea0f2c0031529072e0018bfa8363000c43b41af80062bd20d6c0031551064e0018b008323000c50a418980062bfa0c3c00315f905fe0018ac882fb000c527416f80062e2a0b5c003175905a60018bca82c7000c59a414b80062cea0a0c003167d04f60018b288257000c5a7412980062c7a08fc003176904560018c2a8227000c4bd410180062b8a07fc00316ed03be0018c1c81cf000c60b40df8006300a068c3b30aa60d24404876307a6071432f844881973a4c72040c389ca125205dc73907e6107a03ec68700f902e634189d6816b31ac09f8f23128a1dca057c3570f7502ae3a081c4813b040464940938e661c7c2088e8c8123156c0b5407b8542272a039c0ed016900d62a6819f004f1b2c29183f6804b1cb40fb400b898e1f140b1400781fe000e00381890016) (ReplayFast.packedGroup 6 0xa6c5f4404f809e01da091c25b069d04360ee8a0e8217077450040fda0b21c4c37c40f582aa00244068e0881e70df41bd8a0081db23ac49b40eb8c3e0072060c1770d2a0ffa018c15d006102b62e286ea814f02b44b1406f800e077c0ec806f141e28b4385817880e7339c02d406f800e078400381d903be01bc385845f12c62584673897e80df0434003c007035a01cc0c4806f040a06bc053820b03e6044c0ed819108ce1eaa053c1d1023e064426d8112800f01cc0c48101014e0e3419c82bd000e076c01d81d5032207e4105835d0b41029e080806f00e606240d781e50182000c0c3862b014e07e40b781db03aa064410580f51d860ebc0a540a780760304001818700b60794080806f040a01cc0c481af0a9204ac07d81fb014e05f43fc820b067e3adc0a840c183ca01bc10280730312030407581f9007603b2075c3b10532044c0ed81ab0321030603782050202357c0fc803b02260304153817c818304040d78549025614e2039c06f040a02cc076406f820206bc00e806f031205a429d80b30dfe17ec38481e50326061c36680730fb607444048191033a0e0c06081ad075a0aec1938276818300740c486ff032602cc03981d10226056c079406f820206bc03781930182076c0c880eb035a00ec0fc82831abd03ae0ed819103260a0c17840c1820201bc0c9807302261b5c00e870f018203cc0af82b502f903060378193020201cc0e88191035a0a0c66240738226045c105406f8dae09940d781010a9200743728003025603ac089800700e6029c105806f0322042c07940a7877607442af81cd0182048a039c6e50006061c0d6866502260e3c00e81e50c560aec19380730416068c0e88191014e1fc4313812303da130c0a68cf504e503ae3728003030e04040d781db04c6064410580eb035a084c07e81e51dba1e2c32d40fd84c6082c026813c81d7098c10581db032200ec07e81f880df06a40f281890e1e03ac037412b82c21c2c0b081e103b2077c394812b141e28b40bccae719ce04320b0c161020103ae4ca80eb00061d8c776818682570584382805b003a1c2c38681df02e607640f08571029e006c095848913f904ae22f812a82c3058422f811282df07cc089416182e6098c0ed80b3032a082c0c88189007604f60fc87210eb104ae4be816112ed0436382805a81730fac3b5401b821a25fa001c05b0e02016c001870302de07aa001c05b02f223dc05c801d0df6062400181af041606c408d801b009a1c0c0c881e503d604040558937074a1cf4190813d0ec604aa0bcc05b0e02016c08f81130e060adc0f54123822603ce15181f881db0abc089405b80b62b0446c807f80fe28e40eb819280ff016c560819300fe29bc07681fd160e046c1508711150e09640dd80f302f103b602d88da80ff016c1568ac080b7016c537827b055e260202dc07f0326078402d8a8680ff09a451c801d03261c2c58381df14361eac3fc8eb703c2260412c838b071e2ba42a880ed038e26240e1835300fe02a40b9869304ce048c13a8a9b107a07fc2e085e5043909ee0f0819284d307640c9426783261c2c583870d0d262c143158a9a837709644c081e103ba2b0450d8ae9003a2604069888701560acc2d98a551dae1f8a079c707160e03a40dd8a9b0e1a099c13483a5130207745748a1b0aa203cc3b1861a84d30adc133c1eb0e022b020afc341062a057c1428d2f087617242f9425d844a095e0708974818f02dc063896e84a7051c4a242518f360072120c0db03c508e606d801c846f0a7c1518bec83ef0adc40641bd856a0abc15b8b82800b1bbc002419f83ee1f34118412d896a04b473a84a51cf904b624f8256806f0ecc0de803703c204b469f8e00806f06f401b81dd033d07d615989fe837b077467381f503ba339c0de819f9ad209a201bc1dd033e0e1401b81e106e604b201bc1dd006e07d60f08a08806f077401b879d100a277450741bd803a034c0ee81bd116e28141508a0304b23b5c19483e50f3a16ca0dec1dd033f281c3978aa2825b067c55e812d11ad067e2b8801d03fa2afc0ee8a090c56351c2bd8ab682a7038455a412d83ba28240fe8abf0f221c044048e011581049e6f2828a821308dc0de409b8212024a005c54d0a560e940cf837f0d9615f4005803508de131c3fc880102a604b475b81f50e6215cc0e3812701360f3421b87448017002c2f0412d87ae04b211bc23711223a92057c36319d202ba107c20f04020724747420f9d2e033c7454017841e005a11bc49f093a38d211ac23513460a744df4235856a0a8c5c84077880201da118c40107c507de20081f681c31164070422588d6038210fc41101c1085e20a80e0841f1334070420d88160382100c40901c1072620180e082171a4c0854185839206120b2cf2d02c907be195842c82cf0cc4100407d8ab601f2065c6b50195048e1db812282bf16440af412982523eda051c52b014505160068ea281ff417c7ef809280071c0400140cf881e0382001c20d00060adc08940038e0607ac05c8003028a059a001c7030006033c07f823504c6046c0f5813d04221b2c10783cb0f3a07d4105810101560642067c0b90fca180c38180b303d605bc00d80ce82cf0acc0be400383de000c19e8701042e059c6198263041e05a40c4837f06420f2c3cf8ebb1b36148c0f641678e06)) (q (ReplayFast.packedGroup 6 0x14bc3038f270bd204cc2224025800e01e403a803d003a006c02c811f03ba0784017808b0ba6014435180a9019a108400385bb003a021437e83c50dde09ac70987eb09fa10ac02e806b1bbe0594036810306d2188c312802d006a009451b8a19155a1a3457c4025800e22b40ae85b30f4200941214035800e2c942b08f3d016222b40ae832b048600d455240b18ff62c0a016c02d00b901ae00386fd00ba0074297816100fa05cc016c02d000e057415687b680bb28244c48abe805b2c94456802d06ca13cc2a88bc3141d00be003801d007a01e42b581e103ba006c02c811f09b200bc3928139010a033411487010dfa0f1437787af0f6213f402e84bb00fa05cc39f8141069a0a2c76480f505660664459822114390176003801d010a1c043d787b1078a377c0b28c8d1d920174156806a805f001c03c85bb00ea00f400e852f03ba07840588f6b0e021c1c3038f270bd21114054802f13fe26245294079803601e414740b18b4a400c210407980f201d401e81350841029e1598a1c814b15ac0034079800e078403a803d0036047c00e852f0b7e02942aa83f3014e03a409985930f06110c2868513085e169405f810f00fe01e42e9871103fa1c8c02a4079800e15542eb818b0d6a072c03c886d0c45029e147801a814b40ec147407580ea006c05286e5010a0072052c00700b6000c2ab80a480eb001c0f0856b0036047c00e811b01c228b455a82ad14c607f406988691ac62b9c1c480371e9e06ea035ca6714ca2804535844f14b1006e003806b0b7602ac00e852f00ea182c2f4801b088901ae00381d700d602ac08d80710aae1c0437e81dd029a0f0405382a102a502ae0f0800680d7001c00e80710aae1c040eb81e103ba046c37e80b900360984155806b0042029c05882a101162ad45048a27157e2af403b8f59024a211a053ca7b109a2a0c53a8a2114062a14539837f015501ae00387250272057c0358118814b0f140a640a3800e14bc2dd80751d5a182a042c0070a5e16ec0cb4071800e01fc0f081d700e20a840cd4071800e075c0f08a2114ea0ab452b803703fa2a1200dc01d01a602e200ac0070aaa3c8c042400d800e00ec1cc82590a66068400680eb007a006c00e80db0f361c4436883c504e6005442480710e9219140b64015803a006c01e80150b6e17e40c0401b800e03ac006803b03ba074c00180a70146006c0e0855306fe0adc467896a814725b408b8aa2810b08ec25d4015802a00f62b88006802b001c0ee839904b2074c00a8127047202ba00ac259002a185400e403380ce377a00ac399002a08e479d4015800e00f401d81dd00661bb40068015048a021482f902903090216122803d0066020c6ef841e807b001c0ee839903a60a3c0428fe5010a018c08887531e623d6c00e4033800e003400a81dd073209640e98533034215541288041047612e425d80670e76031413a8ee5006640a428b8f31051d005600381dd073209640e9819504a625142aa813f1e8a3f94147828b06ce06da006c0eb04a209641cc800d01aa3692006c00d1f2a007418a80db002a02947ad400f807a3742006c00d001e068412c83bd07320f5418d8679003a025e06d85f30885003e003800d068200ec0ee839903a63ff4051400d834209641de839907aa00ec006801d1ac608241358710801b001c12c83bd073200ec0ee81d3069e037c007800d01aa012413e801d0bf2044414a80970e21037e00e839901b6028e12c87b51dc901de3aa80068077077c003c14b01be05c40b1814b01be06240c881c3030e06ac05181e51dba1fe475b80070a560e2c3658179041606c410881131a8e03bc0f6819308e204042a88f5903f200ec0d682bb064e0eac3c98077038a071c12a84c302e603a404884a28147052c06f81c30e1e0b2c0c8814b01be06241c581c3030e00740bc820b022603ec1a1816b040a1ef43fc87ff13123adc39680a9053607e401d81ad02020eac2a881c5038e028c074847f0c521a8c0ac830481f705f40e8814b0226013407d41d182fa0a740fc40ab815608ba0e1c1910296037c0c4852b0716000c0bc860d041506f62ee80510ba906be361806183d208fc03041638296058a0d5c1e702f3052c131811282ef04c413a41718e2a1c640b7c6e5000505a604985a5030102fe7a780bf096105860cb809108ee09aa0afc0a5013e1e0a0aec701104501ee15b807a802706f4009896682b7085c10080cf1b6905562ee80510bbd05461d0844c829b16c402885dc8297117c080413d8bba01447ae412b856608d2094c52f208d045611b89e305422722059c1f70ad101de31582cc80a316940288077003a110c80c80a9016626240c840b380ee16942d4801d1fea406402885d1016604542038442822b03844058b328167078403bc5d104b901462e880e1044a014403b81130e1627d203bc0510ba203840f0807680a31744070822500a2044c03bc0b3022901462e880e102e208942e7807713c201444f585310bee0ab44dc40518b4a169c2bf84fd0fd6110c21889f513e63b84094836b1b4601444e885711e5e27b4316820e80ef01dc2e880e102e216a42d2812b18463fd41568bde825716942d385d103fa14fc37e835706b63bd4070828d055a0a845e640778ba203840b885a50b4e2afc60681fd0a7e110c5ea86fd06ae0d6c77a81330522) (ReplayFast.packedGroup 6 0xa844b3888312da3aec19882590152008c4b540b5804a000400d803712c225fc4ba80b38506324a057c001015740c400d40718002095a037c00101f1016602c818f134d006e000896f005e000400d897d00de0004016805b006a00ec4b0897f12c625d44ee88091d7601c4054c00112c225dc2be897e8137000405b4095855a259a032c2a112d1018e218804080471b3c011404b80c60194025408d80023fe2040c0810329022e03280d0811301640c14087883e02e202ec05d1e35015602a8fd6810b000c7564015802a09e2041c055091d020602e80b480eb123c03a8475199901fe00080b3014d01f6000877080c300040f1405180021c6a020c089010600a2019c0930066107a009c03d01710026009803d0012033a01fc0511e5500e600681e2802700e4009800100de03ba01cc22b001200e401e803f0b4a110c27e9057011500fe01f818b20ae403c0354039807a08ac01c8009083d004e11580090026010401e841e808308ac01cc0010129004e020806100fa0a3c098844300d610bc09a8039006a004a030c5a5088604c4803828f0e9a020407980848083010412c80610b4a20747fa82031b9d0186020806100fb09ac042406184b23be4147835702ed010602185a901c6043c2dd8233051d00fe0c584bc801308ac07d8009007e040c02085c307ea01f42c2806b0a0e024c2bf8443085e08ac1e88061011a009435c8219010e02bc77c807e810f0854043901c811b0f441a787111fce0e5c09180878002126203fc00101dd01860b780210699010607d800900d6110c115803f020609c418c804100c201f620c80e680c301ac218850d000608ac0498739017616141e88711069a0d3c03e87d301e2021c0f14041800600f40b787390176065c24d803d01261a5c21a859700c200ac0208e91033e120c2408e0c80c308ac0498001011900fe2df806b088610bc2e387ac801303ec081800901ce08ac20c803f026e026a004c0a9001202ac137400981f616fc0548103045600242eb8725035d002620b8725045617342d3806100123a8c0008da3036606d40914009882e17342d385a5000e01fc27e87250456018421883f3019a0d34014807d06e21c440d980bd0011033611580cd002502a608180fb000604142df85f31d5a171c087841709fa1c9406980a907a20182054c0a901920364115871100fa0d3403040d381b6034c03780a90e2203040f1410581a608ac08280671611041e001810f0be64052081c22b020e040a071c00301c5041e00185bf0b52043c071c42f1d5a038c0354103800208ac0818105807a024a081c0670f0d04063cd81e281f700f41158001012a024c11587250b7e17642d48fc900c103d616f81e281e700bc00940ef845604aa073c92501cd03b6123834e819f108406740eb8b7e06f2074c5911aed03862c18c7481bf204409640d58b7606f4722824b084102fe517899b132202fc4cc404b80960732024c13f009200a2018c055006103460018f1b092204fc01440c58b1215fc37580211e4502be1ab80ae8173031405c40cf82b6033c6db81c91b75033e106821f1d0d01a615b82a113190016034850d1d0617a400284b8818b08040678e888187000c0d38ee2817f05444c740b99d1a072474a40078da6001a058c129000d02a61268006814f0424003408b8f92001a02bc057000d01fe3f5800680f3098400340758186001a038c0d1000d01b613f800680a7014c003406b8f06001a034c555000d0176272800680b3138c00340558a5a001a028c557000d013637e800680971564003403783a6001a01ac70b000d00be3828006805b076400340258e0e001a00dc70d000d00562998006800714bc0034001800e07840008153055a001c00d80150dca000c0f0800101c22ad45728a6303fa2b9c295811f145a1424548804d0f65006e00080e10035005600381e1000e005408f807f005a00940ee88aa805b001c0ee802c804b001c00a810a803704340034015800e047c03f80150156006c5168ab5006e22c200dc00101c1005600381e1023e005402a81fd146d0056000807f00e200540d4815301e6149c45880070aa6053c75a82ad136605cc07483212016296c0f7870714d5005603f855300e200740fe80d304b22b9c55f8eb506fa26cc07482b314a60c5476b8aad06462a62000c00703ba07840eb803d000200540fe801b004a01fc038802d06fa029c3b68037045a0ef417e402d800e07f44fe80371431009600381dd03c2075c01e8015003600040fa8007007a07740f081d7002a006c00080a7020a001c01e870103ba07840eb801503fa006c0008551004a013412c8ec105720a2c07480ec804b0acc127401b800e07f400e8a09144e2ad455f80370912016c0018ab7157a351c2be8a8b0ff2013475b8f5914e9005600381e100d2000601e80010116024a000c007003a14bc03c85bb004a034c00086071e4e097a000c007003600940f08075003a034c130800103ba07f403c85bb007a047c29785570e020f14111826b179e022c35186ef002a0514103804b02fe0584124800906ee05cc190802d005e2b9c1108abe805f007440f8a09142e059c502402d803a248c51b4015800e041c3808059023e229c23d82c70cae3a8c319807d002900960038079003a009401686fd1c2604cc221402d800e009403c85bb003a))) (q (q (ReplayFast.packedGroup 5 0x2600480a50046004415580790042002e0268046801302940008979002200dc00c81a5004605bc368803d00360f2400180090b1611ec3338f190a2e021c06780a101c2091c03788111cf5002605280010036008c02680db004a25e400882ab006e06941e4816f007a1b4400180090016145c215801f02ea02b40f1401f8002260c4d489ab136226bc0ce8549004d002e052800101b625e400882ab004605bc026801b079200e42bf8021003e0f141e3800b017d007e052801100461be45df801e807317cc27e401f807a1712008c001006e006400881a5003e00f4011816f009a1b4400d83c90dde1bdc01c804101b6018c4bc8ddf0096016c0a1814900d2086c0c2406980fe0e4c136836e80b7029400080370032000c00d83c9007a008c36886ef0082036c0318ddf009a05bc37b8039034a3f4c0438bbf014605d44988f490ad2016a025c0a5000200646ef8011034a000c0254063800203d202dc0a50002008c01e86ef003200440d2816f000625e46ef80a70097051c7e9808702ea0352020c0a500461b44026816f006e00f437786f7007201e40838bbf0b86107a01ccf9f058e24c432b4037800200f400d80230792010401b804b088601e47b180e51f3e088c01c404b800200dc00d83c9048100de011803d00821bdc0b780370182033c20f804b00b6036440b405b888601ac03187ae806f000401e80370346008c02086f70dde05bc026801b07920114014844300d603940028f9f031a088c408811c80530364064802902ae269a022c079105a0364064823d01ad0106052803d00461b4402d80c300d202bc3758041105601e42fc80d9008a055c3b74041814a0f1c0b785c501822efc06780410096175c803807880d30aac011804d01b601e4034405b8046143427e806b0bf2036c02d86eb015d01a605280230042011e00d802302de0004023405b9056379a023c97712fe25f40a8896c808b00a43e5809f0161002e011816f009a099400d800107920a84423807b022a002c4c34017800200f400d83c905420454034801713790096000881a8047016c02380370002008c4ba801b004a00040598960804b00044bf40238002008c00d83c9055a01c4012896707b23b842fd8443010a13f4090805d008a02244408978808f02bc02d80230002006c023850b0129011e054809a8047000400d83c900b6008c02380c7003602a4000897712ea258404e896a81530004006896312ea06e475a40478002008c00d805b013602a406d896312ea3ad40dc8f05008d02a600080230155026e04d801a8047000402d80b5003625d4000803712c20df44be8c930a9e0ab40f788091366) (ReplayFast.packedGroup 4 0x2e0b7802280131aa40aa40058006008c01e816f02aa1bcc002400780021d0c0f14005814a014c07e808680070294011803d00360f240b78009000a000c00386f30b8a2efc188869108e6020a003c001001200f4011801b0792002c0038083092a1f9c2fc847301ca1bac7fe400b814a0004011800b1e9e019400d400b800200f40048005001a006c1e48023000625e40b786f70066028c26c825904d611cc0b2805d00ee0b8402f80de8007000c005400d8afe169c39c400b814a0f0415586f90cce008434285c50be6169c0034003800201f40b7804d0da2000c00581e3018201dc20f80a31d9a01d407685a702f5002e06d86c70fce00343b280e90c15001605280010012008c368801b079211c463580c3000a1a1c19b8059025e078a002c001014a00246278c6b08e200f400d83c9000a078c7fe80810d8e110c11384ba800b0004052801b0792008c0b780091022313c63580dd0da200f403e85eb08e2030c23f804d04ca10d40df83c7001600443778005008a20dc30e802900ae023404580490caa00ac40e81691f3e08ac14080191b62003c6d440198032374c6f8809901ee12cc0274019801e08c46ee8dcb0f52026481680f6802311c4375882b00aa3a02005c471006204fc16f8091044e3a02004c02300220024430800b0045)) (q (ReplayFast.packedGroup 3 0x8c01e8003209a05bc033800981d6024a003c02302de029400080050006008c026803d000e00242ee814d01960d841fe8569041d00260018012800f000c01e808700a2033a002c0a5000600f40028007039e3f7c00585dd0012091c0674009814a008c00180070016001409e86eb007e00f40e78fdf000225e401e801b079220440ca812c800f008c0b780a50002006c1e4803d0046000c002800712f2002409d81f1018203f41e083c5002d002682f8012800f0294000806d1f7220dc797904d018a1bac08040058006008c01e801b0792001430b8009001a1a0c2f9881d012e001c049400d8006001400487130025) (q (ReplayFast.packedGroup 2 0xec000c0011569001600281a9037e0182002c02f006a01cc5734001856e0002001c45f00030074000801b012a0294000800b0006008c003816f000a013400d83c9001a2184004905100ce0c1c74986f9011e1c9c4088043002a3c2c08e4009807a008c001800702de0022006c007000600f407f400b800e) (ReplayFast.packedGroup 0 0x3000200140168003145900160018005141e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28431 : (runProg 6 (evenMask 217) (s28431,get4 s28431 0) p28431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h76 h80 h83 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have good : Claims4 f s28431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R (R Z4906 u12 12) u76 76),Z906,Z906⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R Z2783 u120 120),Z7206,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z174,(R (R Z4114 u12 12) u76 76),Z174,Z174⟩,⟨Z1148,(R (R Z4974 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨Z3041,(R (R Z7723 u54 54) u55 55),Z3041,Z3041⟩⟩,⟨⟨Z328,Z4462,Z328,Z328⟩,⟨Z1368,(R (R Z5050 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2316 109),(R (R Z6410 u83 83) u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3296 128)⟩,⟨⟨(R Z536 u12 12),(R (R Z4750 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5313,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R Z6664 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R (R Z4923 u12 12) u76 76),Z941,Z941⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5793 u103 103),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2939 113),Z7344,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4160 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4993 u12 12) u76 76),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2199,(R Z6182 u83 83),Z2199,Z2199⟩,⟨(R Z3075 u64 64),(R (R Z7823 u54 54) u55 55),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u40 Z357 40),Z4556,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4787,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5345,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6724,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4055 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z4940 u12 12) u76 76),Z1029,Z1029⟩,⟨(R (R Z1972 u98 98) u104 104),Z5988,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2984,(R (R Z7497 u55 55) u83 83),Z2984,Z2984⟩⟩,⟨⟨Z276,Z4296,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z440 65),(R Z4625 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1448,(R Z5165 u103 103),Z1448,Z1448⟩,⟨(R u45 Z2383 45),(R Z6544 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3365⟩,⟨⟨(R Z745 u16 16),Z4816,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5391 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R Z6876 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4080 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2041 40),Z6030,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3005,(R (R Z7553 u52 52) u55 55),Z3005,Z3005⟩⟩,⟨⟨Z296,Z4366,Z296,Z296⟩,⟨Z1341,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1341,Z1341⟩,⟨Z2271,(R Z6362 u98 98),Z2271,Z2271⟩,(R u128 Z3198 128)⟩,⟨⟨Z503,(R (R Z4733 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1489 93),Z5207,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2433 u103 103),(R Z6588 u55 55),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3460⟩,⟨⟨(R u80 Z823 80),(R Z4851 u103 103),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1733,(R Z5487 u103 103),Z1733,Z1733⟩,⟨Z2681,Z7086,Z2681,Z2681⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4910 u12 12) u76 76),Z922,Z922⟩,⟨(R u40 Z1823 40),Z5666,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2835 u120 120),Z7245,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z183,(R (R Z4118 u12 12) u76 76),Z183,Z183⟩,⟨Z1194,(R (R Z4979 u12 12) u76 76),Z1194,Z1194⟩,⟨Z2157,(R Z6130 u98 98),Z2157,Z2157⟩,⟨Z3045,(R (R Z7735 u52 52) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1377,Z5057,Z1377,Z1377⟩,⟨(R u109 Z2320 109),(R Z6422 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3303 128)⟩,⟨⟨Z555,Z4758,Z555,Z555⟩,⟨(R u29 Z1509 29),(R Z5319 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R (R Z6676 u54 54) u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,(R (R Z4927 u12 12) u76 76),Z962,Z962⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5827 u103 103),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2958,Z7367,Z2958,Z2958⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4997 u12 12) u76 76),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2221,(R Z6194 u98 98),Z2221,Z2221⟩,⟨Z3080,(R (R Z7844 u54 54) u55 55),Z3080,Z3080⟩⟩,⟨⟨(R u24 Z365 24),Z4568,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1418,Z5122,Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R Z6512 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z671,(R Z4791 u103 103),Z671,Z671⟩,⟨(R u29 Z1564 29),Z5361,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4062 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1036 u83 83) u88 88),(R (R (R Z4944 u12 12) u76 76) u103 103),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5996,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2988,(R Z7516 u52 52),Z2988,Z2988⟩⟩,⟨⟨Z283,Z4314,Z283,Z283⟩,⟨Z1304,(R (R Z5016 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2247,Z6260,Z2247,Z2247⟩,Z3102⟩,⟨⟨(R u65 Z452 65),(R Z4648 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1457,Z5177,Z1457,Z1457⟩,⟨(R u45 Z2393 45),(R (R Z6552 u54 54) u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3375⟩,⟨⟨Z750,Z4823,Z750,Z750⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨Z2663,(R Z6946 u83 83),Z2663,Z2663⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1106 24),(R (R Z4961 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6058,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3023,(R Z7585 u83 83),Z3023,Z3023⟩⟩,⟨⟨Z300,Z4382,Z300,Z300⟩,⟨Z1347,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1347,Z1347⟩,⟨Z2285,Z6374,Z2285,Z2285⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R Z507 u76 76),(R (R Z4737 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),Z5251,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2468 80),(R Z6630 u52 52),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3488⟩,⟨⟨(R u80 Z827 80),Z4863,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1765,(R Z5534 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R Z7091 u55 55),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4914 u12 12) u76 76),Z926,Z926⟩,⟨(R u40 Z1831 40),Z5736,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2839 u103 103),(R Z7307 u83 83),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z190,Z4124,Z190,Z190⟩,⟨(R Z1198 u88 88),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u98 98),(R Z6150 u54 54),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3049,(R (R (R Z7755 u52 52) u55 55) u98 98),Z3049,Z3049⟩⟩,⟨⟨(R Z348 u103 103),Z4506,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1396,Z5066,Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R (R Z6430 u54 54) u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R Z559 u76 76),Z4773,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),Z5329,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),(R Z6682 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R (R Z4931 u12 12) u76 76),Z992,Z992⟩,⟨(R u109 Z1906 109),Z5958,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2969,(R Z7386 u52 52),Z2969,Z2969⟩⟩,⟨⟨Z262,Z4234,Z262,Z262⟩,⟨(R u24 Z1218 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2229,(R Z6214 u54 54),Z2229,Z2229⟩,Z3087⟩,⟨⟨Z380,(R Z4590 u103 103),Z380,Z380⟩,⟨Z1426,Z5136,Z1426,Z1426⟩,⟨(R u109 Z2358 109),(R Z6520 u55 55),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩,⟨⟨Z696,Z4797,Z696,Z696⟩,⟨(R u29 Z1568 29),(R Z5374 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2574 u98 98),(R Z6829 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4067 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1040 u83 83) u88 88),(R (R Z4949 u12 12) u76 76),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u40 Z2032 40),(R Z6008 u52 52),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2992,(R (R Z7525 u52 52) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z288,Z4328,Z288,Z288⟩,⟨Z1321,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1321,Z1321⟩,⟨Z2254,(R Z6274 u54 54),Z2254,Z2254⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z476,Z4684,Z476,Z476⟩,⟨(R u29 Z1468 29),Z5190,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R Z6562 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3413⟩,⟨⟨(R u80 Z806 80),(R Z4830 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5441,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2670,(R Z6953 u52 52),Z2670,Z2670⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4096 u12 12) u76 76),Z141,Z141⟩,⟨Z1139,(R (R Z4966 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u109 Z2110 109),(R Z6078 u52 52),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3030,(R (R Z7625 u54 54) u83 83),Z3030,Z3030⟩⟩,⟨⟨Z315,(R Z4392 u103 103),Z315,Z315⟩,⟨Z1353,(R (R Z5040 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2294 u76 76),(R Z6382 u54 54),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z511 u76 76),(R (R Z4741 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1497 93),Z5270,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6638 u55 55),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4878 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨Z2769,(R Z7118 u98 98),Z2769,Z2769⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3976 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4919 u12 12) u76 76),Z931,Z931⟩,⟨Z1853,Z5768,Z1853,Z1853⟩,⟨(R u113 Z2927 113),Z7313,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2188 u98 98),Z6170,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3062,(R Z7785 u52 52),Z3062,Z3062⟩⟩,⟨⟨(R Z352 u103 103),Z4532,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R Z6444 u83 83),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R Z563 u76 76),Z4781,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1534 93),Z5335,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R Z6692 u55 55),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4050 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u40 Z1937 40),Z5976,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2976,(R (R Z7491 u83 83) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z267,Z4258,Z267,Z267⟩,⟨(R u24 Z1222 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2237,Z6238,Z2237,Z2237⟩,(R u128 Z3091 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4611,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1440,Z5148,Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z6528,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3353⟩,⟨⟨Z714,Z4804,Z714,Z714⟩,⟨(R u93 Z1582 93),Z5381,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),(R (R Z6842 u52 52) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4074 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6016 u55 55),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z2996,(R Z7535 u55 55),Z2996,Z2996⟩⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨Z1329,(R (R Z5026 u12 12) u76 76),Z1329,Z1329⟩,⟨(R Z2266 u12 12),(R Z6350 u83 83),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z491,Z4726,Z491,Z491⟩,⟨(R u93 Z1485 93),Z5199,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z6578 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3451⟩,⟨⟨(R u80 Z813 80),Z4839,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2677 u120 120),Z7054,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4103 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1144 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6086 u55 55),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3034,(R Z7712 u52 52),Z3034,Z3034⟩⟩,⟨⟨Z322,Z4436,Z322,Z322⟩,⟨Z1357,(R (R Z5045 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2312 45),Z6392,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨Z528,(R (R Z4745 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1501 29),Z5295,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R (R Z6656 u52 52) u54 54),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4887,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),Z5601,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2779,Z7177,Z2779,Z2779⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R (R Z4907 u12 12) u76 76),Z907,Z907⟩,⟨(R u40 Z1819 40),Z5612,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2828,(R Z7216 u83 83),Z2828,Z2828⟩⟩,⟨⟨Z177,(R (R Z4115 u12 12) u76 76),Z177,Z177⟩,⟨(R u24 Z1149 24),(R (R Z4976 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2151,(R Z6118 u83 83),Z2151,Z2151⟩,⟨Z3042,(R Z7725 u54 54),Z3042,Z3042⟩⟩,⟨⟨Z329,Z4466,Z329,Z329⟩,⟨Z1369,(R (R Z5054 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R (R Z6412 u83 83) u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3297 128)⟩,⟨⟨Z550,Z4752,Z550,Z550⟩,⟨(R u29 Z1506 29),Z5316,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z6666 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z957,(R (R Z4924 u12 12) u76 76),Z957,Z957⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5794 u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2942,Z7346,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2204,(R Z6184 u83 83),Z2204,Z2204⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z7825 u54 54),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4558 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1414,(R Z5094 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2335 45),Z6506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4788,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5353,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6741,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4056 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4941 u12 12) u76 76),Z1030,Z1030⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5990 u98 98),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2985,(R Z7498 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z277,Z4302,Z277,Z277⟩,⟨(R u93 Z1292 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z441 65),(R Z4626 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1450,(R Z5166 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2384 45),(R (R Z6546 u52 52) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3366⟩,⟨⟨(R Z746 u16 16),Z4817,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5392 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4084 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1091,Z1091⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6038,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3006,(R Z7554 u52 52),Z3006,Z3006⟩⟩,⟨⟨Z297,Z4378,Z297,Z297⟩,⟨Z1342,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1342,Z1342⟩,⟨Z2273,(R Z6364 u98 98),Z2273,Z2273⟩,Z3209⟩,⟨⟨Z504,(R (R Z4734 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1490 93),Z5220,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,Z3462⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4856,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨(R u113 Z2708 113),Z7088,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R (R Z4911 u12 12) u76 76),Z923,Z923⟩,⟨(R u40 Z1825 40),Z5670,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7246,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z186,(R (R Z4119 u12 12) u76 76),Z186,Z186⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z4980 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2159,Z6134,Z2159,Z2159⟩,⟨Z3046,(R Z7738 u98 98),Z3046,Z3046⟩⟩,⟨⟨Z340,Z4492,Z340,Z340⟩,⟨Z1380,Z5058,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R Z6424 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3306 128)⟩,⟨⟨Z556,Z4766,Z556,Z556⟩,⟨(R u29 Z1510 29),Z5322,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z6678 u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨Z989,(R (R Z4928 u12 12) u76 76),Z989,Z989⟩,⟨Z1871,(R Z5830 u103 103),Z1871,Z1871⟩,⟨Z2959,(R Z7377 u52 52),Z2959,Z2959⟩⟩,⟨⟨Z255,Z4218,Z255,Z255⟩,⟨(R u24 Z1215 24),(R (R Z4999 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨(R u128 Z3083 128),(R Z7846 u54 54),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u40 Z366 40),Z4584,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1420,Z5127,Z1420,Z1420⟩,⟨(R u45 Z2339 45),(R Z6514 u54 54),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3331⟩,⟨⟨(R Z693 u16 16),Z4792,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z5363,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z6800 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4063 u12 12) u76 76),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z1037 u83 83) u88 88),(R (R Z4945 u12 12) u76 76),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u40 Z1984 40),Z6002,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2989,Z7520,Z2989,Z2989⟩⟩,⟨⟨Z285,Z4318,Z285,Z285⟩,⟨Z1307,(R (R Z5018 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z455,Z4662,Z455,Z455⟩,⟨(R Z1462 u76 76),Z5180,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2394 45),(R (R Z6554 u55 55) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3382⟩,⟨⟨(R u80 Z755 80),Z4824,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5410,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2664,Z6948,Z2664,Z2664⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),(R (R Z4963 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6062 u98 98),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3026,(R Z7586 u83 83),Z3026,Z3026⟩⟩,⟨⟨Z308,Z4386,Z308,Z308⟩,⟨Z1348,(R (R Z5036 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2290 u76 76),Z6376,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z508 u76 76),(R (R Z4738 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6632 u52 52),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3489⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4874,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u113 Z2720 113),Z7092,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3899 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R (R Z4915 u12 12) u76 76),Z927,Z927⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R u49 Z2895 49),Z7309,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4126,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z4985 u12 12) u76 76),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2185,(R Z6154 u55 55),Z2185,Z2185⟩,⟨Z3050,(R (R Z7761 u54 54) u98 98),Z3050,Z3050⟩⟩,⟨⟨(R Z349 u103 103),Z4510,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1402,Z5068,Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R (R Z6434 u55 55) u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3313 128)⟩,⟨⟨(R Z560 u76 76),Z4774,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),Z5330,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z6683 u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z994 24),(R (R Z4932 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1920 u103 103),Z5962,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2972,(R Z7390 u54 54),Z2972,Z2972⟩⟩,⟨⟨Z263,Z4246,Z263,Z263⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5003 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2232,(R Z6218 u55 55),Z2232,Z2232⟩,Z3088⟩,⟨⟨(R u80 Z381 80),(R Z4592 u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1428,(R Z5140 u103 103),Z1428,Z1428⟩,⟨(R u109 Z2359 109),Z6522,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩,⟨⟨(R u80 Z708 80),Z4799,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1569 29),Z5375,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,(R Z6833 u52 52),Z2575,Z2575⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4070 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),(R (R Z4950 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z6010 u54 54),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z2993,Z7532,Z2993,Z2993⟩⟩,⟨⟨Z289,Z4334,Z289,Z289⟩,⟨Z1322,(R (R Z5022 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2256,(R Z6278 u55 55),Z2256,Z2256⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z477,Z4686,Z477,Z477⟩,⟨(R u29 Z1473 29),Z5193,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),(R Z6564 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3417⟩,⟨⟨(R u80 Z807 80),Z4831,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2674,(R Z6982 u98 98),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4098 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1140,(R (R Z4967 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R Z6080 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3031,(R (R Z7691 u52 52) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z318,Z4396,Z318,Z318⟩,⟨Z1354,(R (R Z5041 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R Z6384 u54 54),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3244 128)⟩,⟨⟨Z512,(R (R Z4742 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1498 93),Z5275,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z6640 u55 55),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4880 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z5551 u103 103),Z1800,Z1800⟩,⟨Z2770,(R Z7165 u54 54),Z2770,Z2770⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4920 u12 12) u76 76),Z932,Z932⟩,⟨Z1854,Z5769,Z1854,Z1854⟩,⟨(R u113 Z2928 113),(R Z7314 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4990 u12 12) u76 76),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨Z3068,(R Z7789 u54 54),Z3068,Z3068⟩⟩,⟨⟨Z353,Z4548,Z353,Z353⟩,⟨(R Z1410 u83 83),Z5079,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2331 45),(R Z6494 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨Z564,Z4782,Z564,Z564⟩,⟨(R u93 Z1535 93),Z5340,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R Z6694 u55 55),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4051 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1001 24),(R (R Z4937 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1960,(R Z5978 u83 83),Z1960,Z1960⟩,⟨Z2978,(R Z7492 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z269,Z4262,Z269,Z269⟩,⟨(R u29 Z1255 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z6240,Z2238,Z2238⟩,Z3092⟩,⟨⟨Z406,Z4612,Z406,Z406⟩,⟨Z1441,Z5152,Z1441,Z1441⟩,⟨(R u109 Z2363 109),(R Z6534 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3355⟩,⟨⟨Z715,Z4811,Z715,Z715⟩,⟨(R u93 Z1583 93),(R Z5382 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4075 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6018,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z2997,Z7536,Z2997,Z2997⟩⟩,⟨⟨Z293,Z4346,Z293,Z293⟩,⟨Z1330,(R (R Z5027 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2268 u12 12),(R Z6352 u83 83),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z3181 u64 64)⟩,⟨⟨Z492,Z4728,Z492,Z492⟩,⟨(R u93 Z1486 93),(R Z5200 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z6580 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3452⟩,⟨⟨(R u80 Z817 80),Z4840,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z7082 u83 83),Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4104 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1145 u88 88),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),Z6090,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3035,(R Z7713 u54 54),Z3035,Z3035⟩⟩,⟨⟨Z323,Z4442,Z323,Z323⟩,⟨Z1358,(R (R Z5046 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6396,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3291 128)⟩,⟨⟨Z530,(R (R Z4746 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1502 29),Z5297,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2498 49),(R (R Z6658 u52 52) u55 55),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4901,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),Z5603,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2780,Z7185,Z2780,Z2780⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R (R Z4908 u12 12) u76 76),Z920,Z920⟩,⟨Z1820,Z5663,Z1820,Z1820⟩,⟨Z2831,(R Z7224 u83 83),Z2831,Z2831⟩⟩,⟨⟨Z179,(R (R Z4116 u12 12) u76 76),Z179,Z179⟩,⟨(R u24 Z1154 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2152,Z6126,Z2152,Z2152⟩,⟨Z3043,Z7730,Z3043,Z3043⟩⟩,⟨⟨Z331,Z4472,Z331,Z331⟩,⟨Z1370,(R (R Z5055 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R Z6414 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z551,Z4753,Z551,Z551⟩,⟨(R u29 Z1507 29),Z5317,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z6668 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,(R (R Z4925 u12 12) u76 76),Z959,Z959⟩,⟨(R Z1868 u98 98),(R Z5822 u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2946,Z7351,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R (R Z4995 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,Z6190,Z2209,Z2209⟩,⟨(R (R Z3078 u52 52) u64 64),Z7830,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4560 u103 103),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1415,Z5100,Z1415,Z1415⟩,⟨(R u45 Z2336 45),Z6508,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4789,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5355 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R Z6742 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4058 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R (R Z4942 u12 12) u76 76),Z1031,Z1031⟩,⟨(R Z1974 u104 104),(R Z5992 u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2986,(R Z7499 u83 83),Z2986,Z2986⟩⟩,⟨⟨Z281,Z4306,Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,(R Z6254 u98 98),Z2243,Z2243⟩,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z446 65),(R Z4632 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z5170 u103 103),Z1452,Z1452⟩,⟨(R u45 Z2385 45),(R (R Z6548 u52 52) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3372⟩,⟨⟨(R Z747 u16 16),(R Z4818 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5394 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z6894,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4088 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4959 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6046,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3009,(R Z7559 u54 54),Z3009,Z3009⟩⟩,⟨⟨Z298,Z4380,Z298,Z298⟩,⟨Z1343,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1343,Z1343⟩,⟨Z2279,Z6366,Z2279,Z2279⟩,Z3211⟩,⟨⟨Z505,(R (R Z4735 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1491 93),Z5225,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u40 Z2446 40),Z6594,(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3463⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4859,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R u113 Z2713 113),(R Z7089 u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R (R Z4912 u12 12) u76 76),Z924,Z924⟩,⟨Z1827,(R Z5717 u103 103),Z1827,Z1827⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7280 u52 52),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4120 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z4981 u12 12) u76 76),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2178,(R Z6146 u52 52),Z2178,Z2178⟩,⟨Z3047,(R (R Z7748 u52 52) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z343,Z4502,Z343,Z343⟩,⟨Z1381,Z5063,Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R (R Z6426 u52 52) u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3309 128)⟩,⟨⟨Z557,Z4770,Z557,Z557⟩,⟨(R u93 Z1527 93),Z5325,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6680 u54 54),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4013,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z990 24),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z1886 45),(R Z5837 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2962,Z7380,Z2962,Z2962⟩⟩,⟨⟨Z256,(R Z4222 u103 103),Z256,Z256⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5000 u12 12) u76 76),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2224,(R Z6210 u52 52),Z2224,Z2224⟩,(R u128 Z3084 128)⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4586,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1422,Z5128,Z1422,Z1422⟩,⟨(R u109 Z2356 109),(R Z6516 u54 54),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩,⟨⟨(R Z694 u16 16),Z4794,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),Z5368,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z6807 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4065 u12 12) u76 76),Z88,Z88⟩,⟨(R (R Z1038 u83 83) u88 88),(R (R Z4946 u12 12) u76 76),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z2003 u55 55),Z6004,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2990,(R Z7522 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z286,Z4322,Z286,Z286⟩,⟨Z1315,(R (R Z5019 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2250,(R Z6270 u52 52),Z2250,Z2250⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨(R Z1464 u76 76),Z5181,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2395 45),(R (R Z6556 u55 55) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3384⟩,⟨⟨Z776,Z4826,Z776,Z776⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5423 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2668,Z6950,Z2668,Z2668⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,(R (R Z4964 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6066,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3028,(R (R Z7612 u52 52) u83 83),Z3028,Z3028⟩⟩,⟨⟨Z309,Z4388,Z309,Z309⟩,⟨Z1349,(R (R Z5037 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2291 u76 76),(R Z6378 u52 52),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R Z509 u76 76),(R (R Z4739 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z5257,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2474 80),(R Z6634 u54 54),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3495⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R Z4876 u103 103),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨Z2731,Z7093,Z2731,Z2731⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R (R Z4916 u12 12) u76 76),Z929,Z929⟩,⟨(R u40 Z1836 40),(R Z5753 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2916,(R Z7310 u98 98),Z2916,Z2916⟩⟩,⟨⟨(R Z192 u76 76),Z4128,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1200 u83 83),(R (R Z4986 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z2186 u98 98),(R Z6156 u55 55),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3051,(R Z7776 u52 52),Z3051,Z3051⟩⟩,⟨⟨(R Z350 u103 103),Z4512,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1407 u83 83),Z5071,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2326 109),(R Z6438 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R Z561 u76 76),Z4775,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1532 93),Z5331,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6684 u54 54),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z995 24),(R (R Z4934 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z2973,Z7395,Z2973,Z2973⟩⟩,⟨⟨Z264,Z4250,Z264,Z264⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2235,Z6224,Z2235,Z2235⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 Z384 80),Z4596,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1431,Z5143,Z1431,Z1431⟩,⟨(R u109 Z2360 109),Z6524,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩,⟨⟨(R u80 Z711 80),Z4801,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z5377,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),(R Z6839 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4071 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z4951 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u40 Z2034 40),(R Z6012 u54 54),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2994,(R Z7533 u52 52),Z2994,Z2994⟩⟩,⟨⟨Z290,Z4336,Z290,Z290⟩,⟨Z1323,(R (R Z5023 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2259,(R Z6280 u55 55),Z2259,Z2259⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z478,Z4690,Z478,Z478⟩,⟨(R u29 Z1483 29),Z5196,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6574,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422⟩,⟨⟨(R u80 Z811 80),Z4835,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2675 u120 120),(R Z7029 u54 54),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4100 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6082 u54 54),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3032,Z7698,Z3032,Z3032⟩⟩,⟨⟨Z320,Z4411,Z320,Z320⟩,⟨Z1355,(R (R Z5042 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z6386 u55 55),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3245 128)⟩,⟨⟨Z524,(R (R (R Z4743 u12 12) u76 76) u103 103),Z524,Z524⟩,⟨(R u93 Z1499 93),(R Z5286 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z6648,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4881 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1801,Z5588,Z1801,Z1801⟩,⟨Z2777,Z7174,Z2777,Z2777⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R (R Z4921 u12 12) u76 76),Z933,Z933⟩,⟨Z1864,Z5781,Z1864,Z1864⟩,⟨(R u113 Z2933 113),Z7317,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z218,Z4148,Z218,Z218⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4991 u12 12) u76 76),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2197,Z6178,Z2197,Z2197⟩,⟨(R (R Z3073 u52 52) u64 64),Z7794,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z354,Z4552,Z354,Z354⟩,⟨(R Z1411 u83 83),(R Z5080 u103 103),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2332 45),(R Z6496 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4784,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5342,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,(R Z6696 u55 55),Z2522,Z2522⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4052 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z4938 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1970,(R Z5980 u83 83),Z1970,Z1970⟩,⟨Z2979,(R Z7494 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z270,Z4266,Z270,Z270⟩,⟨(R u93 Z1281 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R Z6242 u83 83),Z2239,Z2239⟩,Z3093⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1443,Z5156,Z1443,Z1443⟩,⟨(R u109 Z2364 109),(R Z6536 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3357⟩,⟨⟨Z722,Z4814,Z722,Z722⟩,⟨(R u93 Z1590 93),Z5383,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R Z6863 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4078 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2039 40),Z6022,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2998,Z7537,Z2998,Z2998⟩⟩,⟨⟨Z294,Z4359,Z294,Z294⟩,⟨Z1333,(R (R Z5028 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2269,Z6358,Z2269,Z2269⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z495,Z4730,Z495,Z495⟩,⟨(R u93 Z1487 93),Z5203,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z6582 u54 54),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3456⟩,⟨⟨(R u80 Z818 80),Z4843,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2679 u120 120),Z7084,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4110 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1146,(R (R Z4972 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2133,Z6094,Z2133,Z2133⟩,⟨Z3037,Z7716,Z3037,Z3037⟩⟩,⟨⟨Z324,Z4446,Z324,Z324⟩,⟨Z1359,(R (R Z5048 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R Z6406 u83 83),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3293 128)⟩,⟨⟨Z531,(R (R Z4748 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1503 29),Z5302,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R (R Z6660 u52 52) u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4904 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z5605,Z1815,Z1815⟩,⟨(R Z2781 u120 120),Z7186,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R (R Z4909 u12 12) u76 76),Z921,Z921⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7225 u83 83),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z180,(R (R Z4117 u12 12) u76 76),Z180,Z180⟩,⟨Z1190,(R (R Z4978 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2156,Z6128,Z2156,Z2156⟩,⟨Z3044,(R Z7734 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z332,Z4476,Z332,Z332⟩,⟨Z1374,(R (R Z5056 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R Z6416 u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3302 128)⟩,⟨⟨Z554,Z4754,Z554,Z554⟩,⟨(R u29 Z1508 29),Z5318,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R (R Z6674 u54 54) u55 55),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R (R Z4926 u12 12) u76 76),Z960,Z960⟩,⟨(R Z1869 u104 104),(R Z5826 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2956,(R Z7364 u52 52),Z2956,Z2956⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨(R u24 Z1213 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u128 Z3079 128),(R (R Z7835 u52 52) u54 54),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4564,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1417,(R Z5107 u103 103),Z1417,Z1417⟩,⟨(R u45 Z2337 45),(R Z6510 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4790,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5358,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2550 113),(R Z6793 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4061 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,(R (R Z4943 u12 12) u76 76),Z1035,Z1035⟩,⟨(R Z1975 u98 98),Z5994,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2987,Z7513,Z2987,Z2987⟩⟩,⟨⟨Z282,Z4310,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2245,(R Z6256 u98 98),Z2245,Z2245⟩,Z3098⟩,⟨⟨(R u65 Z447 65),(R Z4644 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1454,Z5176,Z1454,Z1454⟩,⟨(R u45 Z2386 45),(R (R Z6550 u54 54) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3373⟩,⟨⟨(R Z748 u16 16),Z4820,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5396 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2662,Z6918,Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1096 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6050 u83 83),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3018,(R (R Z7582 u52 52) u83 83),Z3018,Z3018⟩⟩,⟨⟨Z299,Z4381,Z299,Z299⟩,⟨Z1344,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1344,Z1344⟩,⟨Z2282,Z6368,Z2282,Z2282⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R Z506 u76 76),(R (R Z4736 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z5237,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6596,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4860 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R Z7090 u54 54),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R (R (R Z4913 u12 12) u76 76) u103 103),Z925,Z925⟩,⟨(R u40 Z1829 40),Z5735,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7285 u54 54),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z189 u76 76),Z4122,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z4982 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z2183 u98 98),(R Z6148 u52 52),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3048,(R Z7751 u98 98),Z3048,Z3048⟩⟩,⟨⟨Z347,Z4504,Z347,Z347⟩,⟨Z1383,(R Z5065 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z6428 u52 52) u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z558,Z4772,Z558,Z558⟩,⟨(R u93 Z1528 93),Z5326,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z6681 u54 54),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R (R Z4930 u12 12) u76 76),Z991,Z991⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2965,Z7381,Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4224 u103 103),Z261,Z261⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5001 u12 12) u76 76),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2225,(R Z6212 u52 52),Z2225,Z2225⟩,Z3086⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4588,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1424,(R Z5130 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2357 109),(R Z6518 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩,⟨⟨(R Z695 u16 16),Z4796,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5373,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z6812 u52 52) u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4066 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u83 83),(R (R Z4947 u12 12) u76 76),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u40 Z2031 40),(R Z6006 u52 52),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2991,(R Z7524 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z287,Z4326,Z287,Z287⟩,⟨Z1317,(R (R Z5020 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2253,(R Z6272 u52 52),Z2253,Z2253⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z466,Z4682,Z466,Z466⟩,⟨(R Z1465 u76 76),Z5184,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2396 45),(R Z6558 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3385⟩,⟨⟨(R u80 Z805 80),Z4828,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5432,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2669,Z6952,Z2669,Z2669⟩,Z3729⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z4094 u12 12) u76 76),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1128,(R (R Z4965 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u45 Z2084 45),Z6074,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3029,(R (R Z7620 u52 52) u83 83),Z3029,Z3029⟩⟩,⟨⟨Z314,(R Z4390 u103 103),Z314,Z314⟩,⟨Z1350,(R (R Z5039 u12 12) u76 76),Z1350,Z1350⟩,⟨(R Z2293 u76 76),(R Z6380 u52 52),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u128 Z3242 128)⟩,⟨⟨Z510,(R (R Z4740 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1496 93),(R Z5269 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6636 u54 54),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3496⟩,⟨⟨Z830,(R Z4877 u103 103),Z830,Z830⟩,⟨Z1789,(R Z5543 u103 103),Z1789,Z1789⟩,⟨Z2768,(R (R Z7101 u52 52) u83 83),Z2768,Z2768⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3975 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R (R Z4918 u12 12) u76 76),Z930,Z930⟩,⟨Z1852,Z5756,Z1852,Z1852⟩,⟨(R u113 Z2921 113),Z7311,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4130,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1203 24),(R (R Z4988 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2187 u98 98),Z6164,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3052,Z7779,Z3052,Z3052⟩⟩,⟨⟨(R Z351 u103 103),(R Z4524 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1408 u83 83),Z5073,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2328 109),(R Z6442 u83 83),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R Z562 u76 76),(R Z4776 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5332 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R Z6690 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R (R Z4935 u12 12) u76 76),Z997,Z997⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨Z2975,(R Z7490 u83 83),Z2975,Z2975⟩⟩,⟨⟨Z265,Z4254,Z265,Z265⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5005 u12 12) u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2236,Z6228,Z2236,Z2236⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 Z390 80),Z4604,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1437 u12 12),Z5146,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2361 109),Z6526,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352⟩,⟨⟨(R u80 Z712 80),Z4803,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z5380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),(R Z6841 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4073 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2035 40),(R Z6014 u55 55),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2995,(R Z7534 u54 54),Z2995,Z2995⟩⟩,⟨⟨Z291,(R Z4340 u103 103),Z291,Z291⟩,⟨Z1327,(R (R Z5024 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2263,Z6288,Z2263,Z2263⟩,Z3158⟩,⟨⟨(R Z483 u12 12),Z4722,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),Z5198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6576,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3424⟩,⟨⟨(R u80 Z812 80),Z4836,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2676 u120 120),Z7039,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3759⟩⟩,⟨⟨⟨Z164,(R (R Z4101 u12 12) u76 76),Z164,Z164⟩,⟨(R Z1143 u88 88),(R (R Z4969 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6084 u54 54),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3033,Z7703,Z3033,Z3033⟩⟩,⟨⟨Z321,Z4416,Z321,Z321⟩,⟨Z1356,(R (R Z5044 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R Z6388 u55 55),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z525,(R (R Z4744 u12 12) u76 76),Z525,Z525⟩,⟨Z1500,(R Z5287 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R (R Z6654 u52 52) u54 54),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4886,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z5592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2778,(R Z7175 u83 83),Z2778,Z2778⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z4922 u12 12) u76 76),Z934,Z934⟩,⟨(R (R Z1865 u98 98) u104 104),Z5787,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2934 113),Z7318,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1209 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7821 u52 52),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u24 Z356 24),Z4553,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1412 u83 83),Z5083,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2333 45),Z6498,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4785,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5343,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6704,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4054 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1006 24),(R (R Z4939 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5986,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2982,(R (R Z7495 u52 52) u83 83),Z2982,Z2982⟩⟩,⟨⟨Z275,Z4280,Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z6244 u83 83),Z2240,Z2240⟩,Z3094⟩,⟨⟨(R u65 Z434 65),Z4618,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5160,Z1444,Z1444⟩,⟨(R u109 Z2365 109),(R Z6542 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩,⟨⟨Z724,Z4815,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5385,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),(R Z6871 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4079 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 (R u40 Z2040 40) 56),Z6024,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨Z2999,(R Z7546 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z295,Z4362,Z295,Z295⟩,⟨Z1335,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨Z2270,Z6360,Z2270,Z2270⟩,(R u128 Z3195 128)⟩,⟨⟨Z502,Z4732,Z502,Z502⟩,⟨(R u93 Z1488 93),Z5206,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R Z6586 u55 55),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3458⟩,⟨⟨(R u80 Z819 80),Z4846,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2680 u120 120),(R Z7085 u98 98),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨Z173,(R (R Z4112 u12 12) u76 76),Z173,Z173⟩,⟨(R Z1147 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z3038,(R (R Z7719 u52 52) u55 55),Z3038,Z3038⟩⟩,⟨⟨Z325,Z4458,Z325,Z325⟩,⟨Z1360,(R (R Z5049 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6408 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z533 u12 12),(R (R Z4749 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),Z5311,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R Z6662 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨Z883,(R (R Z4905 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2782 u120 120),(R Z7202 u83 83),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28431 ok28431)
