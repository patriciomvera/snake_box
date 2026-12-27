import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443547838) (lf 8560181044298291658772) (lf 57349)) (node (lf 1044936280432230536) (lf 1144003926019784732) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681079912863791333380) (lf 16643981390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163))) (node (node (lf 1188989884648439812) (lf 3506479) (lf 101166881374256) (lf 1188989884648439812)) (node (lf 1369129474381430828) (lf 954863187500105782) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7181279307) (lf 7896026214343152943150) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 1071947981182058534) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 963886874261880899) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 13288824902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 303139) (lf 11677491246) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 105564793733166) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 16845438984) (lf 1827037) (lf 1827037)) (node (lf 136905775538391) (lf 135249057988616) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1597579) (lf 3514795) (lf 96767089967126) (lf 1597579)) (node (lf 11068262641749675245580) (lf 1144021519279570988) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 56630687948871) (lf 138553498501216) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 3506491) (lf 8560226100085774745656) (lf 42333143932933)) (node (lf 12282405043) (lf 105558351306816) (lf 12282405043) (lf 12282405043)) (node (lf 14027432133) (lf 9298077843139431333934) (lf 14027432133) (lf 14027432133)) (node (lf 16175161549) (lf 1130531061630828592) (lf 16175161549) (lf 16175161549))) (node (node (lf 712727) (lf 3211625) (lf 712727) (lf 712727)) (node (lf 3825655861) (lf 1117010368419266646) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 963882476215320652) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 1130538761970434152) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 13690830915) (lf 11611185285) (lf 11611185285)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1130512367516958732) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957968363702) (lf 127552744914956) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 127553416003606) (lf 10000343173)) (node (lf 26941189349415) (lf 1080971124630487086) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 7527091322972686172188) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1130537656955863062) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3211591) (lf 130855037943876) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 109964249645128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 8855337974269622157364) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063198040236) (lf 1071957876786708536) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 3825377289) (lf 3342711) (lf 3825377289) (lf 3825377289)) (node (lf 136902151184565) (lf 1144052852273938499) (lf 136902151184565) (lf 136902151184565)) (node (lf 14430134471) (lf 9372062994310682837068) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320661) (lf 7305550239107557474312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745419399) (lf 16107462768) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 138550679928886) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 738675560569667598) (lf 1826911) (lf 1826911)) (node (lf 16712130793) (lf 9002749776382260445198) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 7305793448880598712356) (lf 4764852231)) (node (lf 131403519221903) (lf 963869282075697204) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3244369) (lf 134155988795496) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 963882476215304259) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 918834384776822838) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 1130537660042870852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832345229) (lf 3359103) (lf 14832345229) (lf 14832345229)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 15101239497) (lf 1130485978969063432) (lf 15101239497) (lf 15101239497)) (node (lf 9298276040563618513076) (lf 7231952413996934955016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637880999) (lf 810737553593761820) (lf 15637880999) (lf 15637880999)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 130851414065166) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 114359142055956) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 819749701120606252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1130517865612050452) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3244337) (lf 114361021104176) (lf 1006739467)) (node (lf 106114751783085) (lf 963877534855512118) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 1107976778201088038) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108525670533) (lf 3539291) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1117009266760155220) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 9298077853035035983936) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792259289136) (lf 1071971070926241872) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 116559910174766) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 666609718919331852) (lf 2056415) (lf 2056415)) (node (lf 140204444672183) (lf 7674512144379207122956) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1089541) (lf 3211529) (lf 9002839852772854530070) (lf 1089541)) (node (lf 97318390292645) (lf 900815587817930787) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 139654083887216) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 828747553654112278) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797112474035109892) (lf 3408193) (lf 134152767569976) (lf 9887797112474035109892)) (node (lf 16308953267) (lf 1080969471201927232) (lf 16308953267) (lf 16308953267)) (node (lf 13758931085) (lf 9298276001523035996206) (lf 13758931085) (lf 13758931085)) (node (lf 15772262573) (lf 1107982275759226928) (lf 15772262573) (lf 15772262573))) (node (node (lf 5838921751) (lf 3391851) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 1117015863829921888) (lf 8120639543) (lf 8120639543)) (node (lf 16443416725) (lf 7896161338824648720460) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 1597518) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 136351522422836) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1071941932861472780) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 8559955861018387841038) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 61027123601455) (lf 1144009973803499566) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 7822320292945868685340) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 10067337238) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3375433) (lf 9003056051943247773766) (lf 1171471)) (node (lf 134702322573461) (lf 1080973872671359048) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434569) (lf 9150503893848021368884) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039062795190444) (lf 1130538758749208632) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 153935386148872) (lf 3473785) (lf 153935386148872) (lf 153935386148872)) (node (lf 516157) (lf 98966515908636) (lf 516157) (lf 516157)) (node (lf 14967038103) (lf 9298239993616737894484) (lf 14967038103) (lf 14967038103)) (node (lf 134706483601589) (lf 7305577260705321746440) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15503515783) (lf 16643981379) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 12885540928) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 1130500273023090702) (lf 794719) (lf 794719)) (node (lf 16712114361) (lf 9002803819577788989454) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 8781541981979301953572) (lf 9597689991)) (node (lf 131403384938639) (lf 1116991674574110772) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399365) (lf 7527082324569524437036) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 792724804284579878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 1117004870861127756) (lf 31339772796951) (lf 31339772796951)) (node (lf 131955422757064) (lf 9298077847537477845046) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735727) (lf 13154345028) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 157236471185422) (lf 3473791) (lf 157236471185422) (lf 157236471185422)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 123159665344712) (lf 882790748243132424) (lf 123159665344712) (lf 123159665344712)) (node (lf 9298276040562678857908) (lf 7305793433487435923464) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637815461) (lf 900827138327379996) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 139651399532616) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 10403037198) (lf 193520556802128) (lf 193520556802128)) (node (lf 1711436586065559612) (lf 8560027921910960783380) (lf 1711436586065559612) (lf 1711436586065559612))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 6125057705276382412822) (lf 1335429)) (node (lf 11745452171) (lf 954857689941966892) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 139652204838996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1130534358286712852) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3506485) (lf 135251742343216) (lf 13624254603)) (node (lf 132504104607919) (lf 1116999922186387510) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535388872717) (lf 7896107279136445759534) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992209000575352874) (lf 1130504673351368752) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 954862087519248530) (lf 3440993) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 1135023667417153620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200348022960848916) (lf 7822338331533634011208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074449) (lf 1107999867945271376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 136351119769646) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 7305649320498383061004) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 7674728322658879438870) (lf 4630585349)) (node (lf 11611234445) (lf 918829992434565166) (lf 11611234445) (lf 11611234445)) (node (lf 963880284776317062) (lf 6641602571436743295004) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876165) (lf 891797948437413910) (lf 1876165) (lf 1876165))) (node (node (lf 112710479093899) (lf 3522881) (lf 9076689904751377694788) (lf 112710479093899)) (node (lf 31339638579237) (lf 1135012667535679552) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 7527091336166825705524) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517069) (lf 882806692436803640) (lf 16980517069) (lf 16980517069))) (node (node (lf 117657878806662) (lf 3408241) (lf 117657878806662) (lf 117657878806662)) (node (lf 8120705081) (lf 1144037459110920259) (lf 8120705081) (lf 8120705081)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 16846274670) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 109963377180726) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 1107970729880502284) (lf 16980386013) (lf 16980386013)) (node (lf 66528440295481) (lf 7305586271203111387150) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 91270471270436) (lf 13221798021)) (node (lf 34637770711055) (lf 900818892459933748) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532526851584983048) (lf 9298077833243826683932) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040927463) (lf 828752501791981604) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3457357) (lf 135253218738246) (lf 5301985295)) (node (lf 134702591025317) (lf 1135017065582231619) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 9372080995515052818484) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 1130512371275055172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 112160655638556) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 85221681618958) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205973) (lf 7231799291609604079624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11879637157) (lf 16913031292) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 131954281152576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604047) (lf 1130511268139532302) (lf 8523604047) (lf 8523604047)) (node (lf 1024123) (lf 7674728318260832927758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 96768163708966) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 1135006070465912884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13490495625) (lf 9150485875051465343020) (lf 13490495625) (lf 13490495625)) (node (lf 13282196222757368004680) (lf 882796796832153638) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220629) (lf 3539285) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 116561319460942) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 1044943975603830854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15101075613) (lf 10940022812) (lf 15101075613) (lf 15101075613)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 136354475966664) (lf 936833943771676680) (lf 136354475966664) (lf 136354475966664)) (node (lf 69827109511255) (lf 7674737322161552801800) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416589961) (lf 954848888547205148) (lf 12416589961) (lf 12416589961)) (node (lf 1630403) (lf 131955086458956) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 738675560972320788) (lf 843877) (lf 843877)) (node (lf 14093884496544902529118) (lf 8560117993903508357140) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 90170020102166) (lf 1335431)) (node (lf 26941055131685) (lf 1116987276527599660) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 138552827412566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130538756333289492) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3424567) (lf 107764488110136) (lf 1155085)) (node (lf 16174817457) (lf 1144014369366499382) (lf 16174817457) (lf 16174817457)) (node (lf 14027432139) (lf 9298059828740921819182) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 1130512369932877872) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3162467) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008923977362178134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1144024264971239496) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367650955440) (lf 1071984265065775208) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10773348923200854310916) (lf 13422362691) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 828747552983023628) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 7674728317161321299980) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 8560181045397803286550) (lf 2483200005)) (node (lf 12684992677) (lf 954858789453594670) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 810733700068573212) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1044920335768289302) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3227973) (lf 114362363281476) (lf 112711552835717)) (node (lf 64325255864341) (lf 918844280247222307) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 9150449850652492824628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980418733) (lf 936849887965347896) (lf 16980418733) (lf 16980418733))) (node (node (lf 963870385950048390) (lf 3309941) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 1135043456478969976) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 9371909871923351961676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10847144907794593103878) (lf 15033720928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516143) (lf 117659958689846) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 698139315632504846) (lf 14832803997) (lf 14832803997)) (node (lf 1693419988130267192) (lf 7231862345302922264590) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 96768029491236) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 918841538447507508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 9298275991627431346204) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 3457359) (lf 130855843250256) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 1144024269602144328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078771788) (lf 7896107283534492270646) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 61030076637231) (lf 1130531062973005892) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10478164998020038557708) (lf 3441021) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1007667) (lf 131951865233436) (lf 1007667) (lf 1007667)) (node (lf 16711868629) (lf 698134917183275016) (lf 16711868629) (lf 16711868629)) (node (lf 139104664461493) (lf 82472499068936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416589991) (lf 774708756574732316) (lf 12416589991) (lf 12416589991)) (node (lf 1441187618913452080) (lf 112163608428616) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17114603743) (lf 1130517865209397262) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 108861181181966) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 108862791794726) (lf 13355901063)) (node (lf 35737416622125) (lf 864791194952532022) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638012041) (lf 9372062976718496792620) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404873) (lf 936839992360697894) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3557007381) (lf 3473751) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 136347495546947) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 9372026953419035902006) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 1098987171132375110) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033958556) (lf 11543273516) (lf 15033958556) (lf 15033958556)) (node (lf 2056347) (lf 138550008840236) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130534357481406472) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 114358336749576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828759099600830600) (lf 1080949679992627228) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 46734412161093) (lf 14227767374) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 792718756500865044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 8560172037099036901396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 1148555359906676926) (lf 108861583835156) (lf 90117)) (node (lf 1044936280432214152) (lf 1144000075715338268) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115941660810297348) (lf 16912449614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 3522863) (lf 8781532981377116962864) (lf 13490004103)) (node (lf 1369155862660497452) (lf 954863182198366262) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15772262603) (lf 8855256906177794457646) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 1130534359494672422) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 1008922871206674499) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 62129454063665) (lf 13288562758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 109962840309806) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 698136016963354636) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 6051198665889813790732) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7231952421693516349462) (lf 1335443)) (node (lf 11068316686594672508940) (lf 810743601377476654) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 98531217785703672605851654) (lf 139653010145376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217674757) (lf 3522875) (lf 114361557975096) (lf 42334217674757)) (node (lf 12148170899) (lf 954868679756505152) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9150539919346505515054) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161517) (lf 1071953478740197424) (lf 16175161517) (lf 16175161517))) (node (node (lf 5838921751) (lf 3228009) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1135024762163740739) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803989) (lf 1080976068271784012) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 15570526312) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369347237) (lf 13691805772) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 117659824472116) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 936833944040112140) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968232630) (lf 134149814779916) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 130851950936086) (lf 11074084997)) (node (lf 26941189349391) (lf 1116988376039227438) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 819740899323330588) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1107970730551590934) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707914) (lf 3227975) (lf 8560226107782356140102) (lf 918828892453707914)) (node (lf 101716973740197) (lf 954873077803057219) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 9150485879449511854132) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080992568731861164) (lf 1130534360702631992) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 153933104447496) (lf 3375481) (lf 153933104447496) (lf 153933104447496)) (node (lf 16711622837) (lf 1144052856904466556) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 9372081008709192351820) (lf 16577650899) (lf 16577650899)) (node (lf 136905641320629) (lf 7674485120582419595272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15503581351) (lf 16107044931) (lf 15503581351) (lf 15503581351)) (node (lf 17114341567) (lf 139650191573046) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 747682759824424974) (lf 6510338135) (lf 6510338135)) (node (lf 16712130745) (lf 9076536752677232869390) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 8560172045895129923620) (lf 2617434119)) (node (lf 131403384971431) (lf 963877534721294388) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638012103) (lf 9150368781461153497132) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 1107975678689460260) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3293521) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1008918473160097859) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353741) (lf 7822338321638029361206) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 1107993270875504708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 16711950549) (lf 738675560167014408) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040563618382004) (lf 7674674271766769500168) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637733513) (lf 819744752848519196) (lf 15637733513) (lf 15637733513)) (node (lf 869299194305118384) (lf 131954818023496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818524) (lf 1098963530759962638) (lf 193520556818524) (lf 193520556818524)) (node (lf 1711436586065756252) (lf 8559964871516177481748) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 127553281785876) (lf 1106053)) (node (lf 11745468587) (lf 900814494413422636) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 131955623329876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 1044920335634071572) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3309873) (lf 127555160834096) (lf 2885804043)) (node (lf 132503030849709) (lf 1008906383028650038) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388921925) (lf 7527136368864564609070) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145161) (lf 1130538757541249062) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 1117009263874179139) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995510293) (lf 9371864829330008408128) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194345) (lf 1130534362313244752) (lf 16175194345) (lf 16175194345))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1130484879725854732) (lf 1826971) (lf 1826971)) (node (lf 136905775440087) (lf 6789077436038792790028) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 872488965) (lf 3227913) (lf 9076626829067826954262) (lf 872488965)) (node (lf 11879686315) (lf 900815593925050414) (lf 11879686315) (lf 11879686315)) (node (lf 127007083520135) (lf 138555109113976) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 1130504671606538262) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3440961) (lf 7674737355146901635140) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 1116998271643877440) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 9372062977818008420398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517093) (lf 1130538758212337712) (lf 16980517093) (lf 16980517093))) (node (node (lf 118209782145171) (lf 3244399) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 1117015865977405536) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 1108016360619688046) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 14228414548) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 138550545711156) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1130534357749841932) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 9002677718788222386190) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 7231871364596804927524) (lf 13221601413)) (node (lf 61026184060943) (lf 1144021519413788718) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 7822338307344378200092) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 16845553686) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239499) (lf 3457353) (lf 9076843028238220197958) (lf 3154239499)) (node (lf 103916265447589) (lf 1080973874818842696) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192783) (lf 9298077846437966217268) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 12349300792) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 3506553) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 100066027552796) (lf 499763) (lf 499763)) (node (lf 16577650887) (lf 9372026969911710318676) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028069) (lf 7674512142180183867400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 100617059360903) (lf 16644595832) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019871287656622) (lf 116561118134336) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6376054863) (lf 828747553117241358) (lf 6376054863) (lf 6376054863)) (node (lf 16712016057) (lf 96766553096206) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 108862657576996) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1116991671687995444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 1130500274633703462) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1135019269370642508) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430988) (lf 9371864823832450269238) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773485231) (lf 16845930564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 157236471513110) (lf 3506559) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564827) (lf 112161729380396) (lf 1564827) (lf 1564827)) (node (lf 136354475983060) (lf 1130511267736879112) (lf 136354475983060) (lf 136354475983060)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 12416491657) (lf 918841536836894748) (lf 12416491657) (lf 12416491657)) (node (lf 614467) (lf 13690847308) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 16845488142) (lf 1843423) (lf 1843423)) (node (lf 16980549821) (lf 9002749779680795328532) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 6493992586751244533782) (lf 1597573)) (node (lf 15772016811) (lf 954857684640227372) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1098963531162615828) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3522869) (lf 7305793459875714990136) (lf 13624270987)) (node (lf 12953460909) (lf 1135007172595253302) (lf 12953460909) (lf 12953460909)) (node (lf 12249052440094493458500) (lf 8265042160611307880494) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1958123) (lf 882802294390292528) (lf 1958123) (lf 1958123))) (node (node (lf 954862087049461892) (lf 3473761) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 1144030864524427348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879316) (lf 7896125307828606435400) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175145169) (lf 1130538760359821392) (lf 16175145169) (lf 16175145169))) (node (node (lf 29140078338053) (lf 12885450816) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 747682759690207244) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 7674584201973245181964) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 8560172038198548529174) (lf 1409392645)) (node (lf 103915728511141) (lf 918841538044854318) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 7379481341585722294300) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876133) (lf 1130512368188047382) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835723) (lf 3547567) (lf 108864805060676) (lf 112711552835723)) (node (lf 64324987412517) (lf 1135014321366990912) (lf 64324987412517) (lf 64324987412517)) (node (lf 43435743043599) (lf 7896026217641687826484) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517037) (lf 1130511270958104632) (lf 16980517037) (lf 16980517037))) (node (node (lf 117659959222418) (lf 3457393) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115288719541) (lf 1117024662070427760) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 1108019659154571380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30239724199943) (lf 14362632278) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1130538755796418572) (lf 15101304989) (lf 15101304989)) (node (lf 66528306077753) (lf 82472901722126) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1105927) (lf 3408159) (lf 7231916400593078714404) (lf 1105927)) (node (lf 61027123585063) (lf 900818886352986164) (lf 61027123585063) (lf 61027123585063)) (node (lf 12101532530700077006856) (lf 1080949679992717340) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 1130504672546062372) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863866925062) (lf 3490125) (lf 9003056057440805912656) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 1135017070347386952) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 7379562420672666271798) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 936856485035114564) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1279072873654419468) (lf 3375485) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516139) (lf 10469621788) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 90170356359204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 7305586267904576503816) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416508069) (lf 17046986878) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 891797947900542990) (lf 778319) (lf 778319)) (node (lf 1040507) (lf 8781532962685419290638) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1144013272338382900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 9298059827641410191404) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 1130511269750145062) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1946329107) (lf 3359063) (lf 1946329107) (lf 1946329107)) (node (lf 65424633258007) (lf 117653516173379) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 8855401025763917086774) (lf 7718232147) (lf 7718232147)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1573020) (lf 10469531676) (lf 1573020) (lf 1573020)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 1130517864806744072) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 8560181037701221892104) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637881009) (lf 954870333855924252) (lf 15637881009) (lf 15637881009)) (node (lf 1663171) (lf 136353133035596) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 14093884496544902529086) (lf 101165002326036) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 7305658333195195957270) (lf 1597575)) (node (lf 24741897609229) (lf 1135001675037114412) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 10403086356) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888523) (lf 3359035) (lf 7674737348549831868472) (lf 24740957888523)) (node (lf 1080969475564880044) (lf 1144021519950659638) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13758980293) (lf 9371846805035894243374) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 936845489918836784) (lf 16040943787) (lf 16040943787))) (node (node (lf 188435) (lf 3260771) (lf 188435) (lf 188435)) (node (lf 9076653868811560468630) (lf 1080981565829988419) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 8855401035659521736776) (lf 16443416787) (lf 16443416787)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927598900822020) (lf 13423370312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 108861046964236) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 108861718052886) (lf 4630683653)) (node (lf 11611185293) (lf 954858784151855150) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 7822230220953321111580) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3293509) (lf 9003056050843736145988) (lf 112711552966797)) (node (lf 64324987297813) (lf 918844288233209928) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 7527172400960118521908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15369609389) (lf 1130517868027969592) (lf 15369609389) (lf 15369609389))) (node (node (lf 1543675913) (lf 3342709) (lf 1543675913) (lf 1543675913)) (node (lf 136902151184567) (lf 1135043458626453624) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419007622332438) (lf 9150666036628746534988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 112434676557187077582389300) (lf 16510050422) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10847144912192639614982) (lf 15033172035) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341871) (lf 123157516910646) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1130484879860072462) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554793) (lf 7305649321597894688782) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 954862087988478004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 6715398563727063498796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1044925283906158628) (lf 16040911047) (lf 16040911047))) (node (node (lf 11678113930) (lf 3539279) (lf 134154378182736) (lf 11678113930)) (node (lf 9002857885867424759972) (lf 954875282128011340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078771784) (lf 8855337975369133785142) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438291535) (lf 1071964473856475204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10537312397) (lf 3473789) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751533025017898) (lf 136349911810076) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101255881) (lf 698136016694919176) (lf 15101255881) (lf 15101255881)) (node (lf 139104664330421) (lf 7305658325498614562824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879637129) (lf 774704902311346204) (lf 11879637129) (lf 11879637129)) (node (lf 12953575609) (lf 13422411848) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 1044920335231418382) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 8781587005880947834894) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 114360350015526) (lf 13356032135)) (node (lf 62125695688749) (lf 864791188510081078) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560226109437932765320) (lf 7379517380278345973806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 1130517866820010022) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704491029) (lf 3490135) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 136352529055822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 7527172407557188288576) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 1835200) (lf 13087637548) (lf 1835200) (lf 1835200)) (node (lf 9224227824150015983770) (lf 139649520484396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007711) (lf 1130537656016338952) (lf 1007711) (lf 1007711)) (node (lf 113039213253971786519593046) (lf 127552476479496) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1044936280432230564) (lf 1116978477548462108) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 55531042086981) (lf 14362001486) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1130500273425743892) (lf 1892581) (lf 1892581)) (node (lf 140204310388927) (lf 9002893894868871446548) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 8560226080294565445652) (lf 90119)) (node (lf 1400875) (lf 783720904101576748) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 17046683726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351))) (node (node (lf 13490004101) (lf 3178801) (lf 107763951239216) (lf 13490004101)) (node (lf 1369155863667154990) (lf 963870386754863158) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 1098969578946330662) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 1008922877850550356) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 8855355995265201438784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662138928) (lf 16845946950) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 112161863598126) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1130481581190922252) (lf 1810587) (lf 1810587)) (node (lf 140204444672231) (lf 6493920523659648335884) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7305739397988488773654) (lf 1597587)) (node (lf 11068316684945203691532) (lf 819750800632234030) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 792718756635082774) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3350935) (lf 127555697705016) (lf 42334217805837)) (node (lf 16308936883) (lf 963875879145463872) (lf 16308936883) (lf 16308936883)) (node (lf 14027432077) (lf 9298113871936450363438) (lf 14027432077) (lf 14027432077)) (node (lf 16980467917) (lf 1130534360165761072) (lf 16980467917) (lf 16980467917))) (node (node (lf 3691175955) (lf 3309929) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 1135024766928781398) (lf 4362543159) (lf 4362543159)) (node (lf 16443416773) (lf 1135019264605536332) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 16846225512) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148056197) (lf 1335374) (lf 12148056197) (lf 12148056197)) (node (lf 16980091037) (lf 123157382692916) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1130517865075179532) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 135249326424076) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 134150485868566) (lf 13221568645)) (node (lf 26941189316623) (lf 1116988373153112110) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 7896026204447548293148) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130538756467507222) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 9002947965552190685254) (lf 7527046286980775231620)) (node (lf 134702591025331) (lf 963880277192015939) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 7822338320538517733428) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063197843628) (lf 1130537659237564472) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 153935386165268) (lf 3424633) (lf 153935386165268) (lf 153935386165268)) (node (lf 16711688377) (lf 94568469331996) (lf 16711688377) (lf 16711688377)) (node (lf 14430134423) (lf 1080980466318344270) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576213) (lf 78074452492296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282290311) (lf 16107724912) (lf 12282290311) (lf 12282290311)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 1130494775464869902) (lf 6510338127) (lf 6510338127)) (node (lf 16712114409) (lf 90169483231246) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 107763145932836) (lf 4764917767)) (node (lf 105015105872015) (lf 1008905283517022260) (lf 105015105872015) (lf 105015105872015)) (node (lf 13490512009) (lf 9371729710346070769708) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 11007123492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3277139) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1008918479804039244) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 7896125297933001785398) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 1130538759554515012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6375530511) (lf 3408255) (lf 6375530511) (lf 6375530511)) (node (lf 2056381) (lf 100067101294636) (lf 2056381) (lf 2056381)) (node (lf 16711852233) (lf 1130494775062216712) (lf 16711852233) (lf 16711852233)) (node (lf 9150688575524852891828) (lf 8560117987306438590472) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416589989) (lf 864780749122306076) (lf 12416589989) (lf 12416589989)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1107970730014720014) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065756220) (lf 82473304375316) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 134150351650836) (lf 1138821)) (node (lf 11611234443) (lf 900827139401121836) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 136353669906516) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 1130531059751780372) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3391797) (lf 130853695766576) (lf 9597722763)) (node (lf 12953460911) (lf 1080971125167358006) (lf 12953460911) (lf 12953460911)) (node (lf 44535388921869) (lf 900815588220796974) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016073) (lf 11141341222) (lf 16712016073) (lf 16712016073))) (node (node (lf 810733704834072708) (lf 3375457) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 1135023665269669972) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 9372062987713613070400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 1098992668690514000) (lf 16175194321) (lf 16175194321))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 123156980039726) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 698140415009931276) (lf 1728715) (lf 1728715)) (node (lf 136905775440055) (lf 9002686724887965515788) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 101165136543766) (lf 1409359877)) (node (lf 95119232770189) (lf 900815587818102830) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 139654620758136) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 882790749182656534) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121271134789636) (lf 3473729) (lf 8560181070686570725444) (lf 9887797121271134789636)) (node (lf 8929043885775664726162) (lf 1116998268757762112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 7084369478396991160372) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175112397) (lf 11812429872) (lf 16175112397) (lf 16175112397))) (node (node (lf 118209782145159) (lf 3285391) (lf 118209782145159) (lf 118209782145159)) (node (lf 66524816023605) (lf 1135030262339436640) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 9150539935839179931724) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 1130538762373087342) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125906229436549) (lf 14227767363) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 1098963530625744908) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393833) (lf 6051207674188580175886) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 25841409253391) (lf 819754099167117364) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 7896125283639350624284) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301723147) (lf 3375437) (lf 127556637229126) (lf 5301723147)) (node (lf 134702859493557) (lf 1117002669690388552) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 9371864822732938641460) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 16845832248) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 105563585773596) (lf 499755) (lf 499755)) (node (lf 14430036119) (lf 9372081013107238862932) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028053) (lf 81372987424776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005875364007) (lf 16912769148) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 1130504671069667342) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933496) (lf 101164599672846) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 114360215797796) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 1116999922052169780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 900814488709169196) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 828753601303609382) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161436819) (lf 3473749) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 1144026466477916236) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430984) (lf 963870381587415094) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 936857584546742342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 157236471513102) (lf 3539327) (lf 157236471513102) (lf 157236471513102)) (node (lf 2056383) (lf 11543363628) (lf 2056383) (lf 2056383)) (node (lf 136353804878024) (lf 891797947497889800) (lf 136353804878024) (lf 136353804878024)) (node (lf 69827109511283) (lf 8560172030501967134728) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15637880997) (lf 107212853329948) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 116561923440716) (lf 680003) (lf 680003)) (node (lf 1843421) (lf 698140415546802196) (lf 1843421) (lf 1843421)) (node (lf 1139548161054572732) (lf 8560036929110215540756) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7305649325995941199894) (lf 1138823)) (node (lf 8633859947400709554314) (lf 963864884029186092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 131955757547606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130537656821645332) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3359031) (lf 7674728341350577111096) (lf 13624500363)) (node (lf 16174686381) (lf 1135007169977540662) (lf 16174686381) (lf 16174686381)) (node (lf 12249052440094493458444) (lf 8855337970971087274030) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925323) (lf 1130511270421233712) (lf 1925323) (lf 1925323))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 1144030862041055299) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308434414017740820) (lf 963880277192065096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175145137) (lf 13959913552) (lf 16175145137) (lf 16175145137))) (node (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1130494775330652172) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 8560027917512914272268) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 107762206408726) (lf 2483134469)) (node (lf 11879686309) (lf 95668451000366) (lf 11879686309) (lf 11879686309)) (node (lf 8486466154191170060422) (lf 7379508363183486566428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 936833944711200790) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3178821) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 31339638464533) (lf 1144019869408149568) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232104501263) (lf 9150404814656219037748) (lf 52232104501263) (lf 52232104501263)) (node (lf 16174915757) (lf 891813891691561016) (lf 16174915757) (lf 16174915757))) (node (node (lf 963870385950048390) (lf 3482023) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 1144046255204073539) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 9150548943038434689100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528305913909) (lf 1130538762775740532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10846928735012479320070) (lf 14362001475) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 516151) (lf 12214452278) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 10403020812) (lf 14832804045) (lf 14832804045)) (node (lf 1693419988264583224) (lf 6125057700878335901710) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 7305703376888051138596) (lf 1006706695)) (node (lf 61026049777679) (lf 900827139937992756) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 9150539909450900865052) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 882795697320525860) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 3539277) (lf 9076843033735778336848) (lf 95667109314694)) (node (lf 103915996881045) (lf 1144024267454660680) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632502292552) (lf 7527136373262611120182) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438324303) (lf 1130517868833275972) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1279072875734867988) (lf 3391869) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1007679) (lf 116558702215196) (lf 1007679) (lf 1007679)) (node (lf 15101255893) (lf 96767426125872) (lf 15101255893) (lf 15101255893)) (node (lf 136905641074869) (lf 7674521149379438624776) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11208532105) (lf 17046683715) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702576) (lf 138551351017536) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 1130512367651176462) (lf 1040479) (lf 1040479)) (node (lf 1007731) (lf 107761669537806) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 107763280150566) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1144013269854871604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638077641) (lf 1080958476085739564) (lf 15638077641) (lf 15638077641)) (node (lf 13282196226605860028488) (lf 891803996086911014) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 117660831105102) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 9298122883533751631926) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374702) (lf 1071965573368102982) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1835164) (lf 13087506460) (lf 1835164) (lf 1835164)) (node (lf 1400987) (lf 131952938975276) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939)) (node (lf 66528440148023) (lf 108860778528776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637815433) (lf 963856087936163868) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 747682760227078164) (lf 843843) (lf 843843)) (node (lf 14093884496544902398014) (lf 7305793440084505690132) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 91269531746326) (lf 1204363)) (node (lf 26941055082509) (lf 1135014320024813612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 16845537300) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3391803) (lf 8560181064089500958776) (lf 42333143932939)) (node (lf 1466419) (lf 900825483422752832) (lf 1466419) (lf 1466419)) (node (lf 13758980237) (lf 7822338317239982850094) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 1130517867491098672) (lf 15772246187) (lf 15772246187))) (node (node (lf 188423) (lf 3309923) (lf 188423) (lf 188423)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 9298122893429356281928) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 1099005862830047336) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414894044026257412) (lf 13690830883) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1130511268005314572) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 9002947933666353479692) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 8560226081394077073430) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 963865983540813870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 9150395794262824747036) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1071941933532561430) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3342661) (lf 9076843027138708570180) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 109962102161480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 900818886755680308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980222125) (lf 1044936279022436408) (lf 16980222125) (lf 16980222125))) (node (node (lf 3825393685) (lf 3252619) (lf 3825393685) (lf 3825393685)) (node (lf 16711622839) (lf 1144050655733727352) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248573974) (lf 9298239989218691383372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434528969722038816768052) (lf 16846340214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1040447) (lf 131953610063926) (lf 1040447) (lf 1040447)) (node (lf 14832738461) (lf 698140415144149006) (lf 14832738461) (lf 14832738461)) (node (lf 16712130805) (lf 8560027918612425900046) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 97318524510375) (lf 954862082686738484) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399367) (lf 7527055302971760164908) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015))) (node (node (lf 11678113926) (lf 3178833) (lf 135253889826896) (lf 11678113926)) (node (lf 9002857885867424759956) (lf 954875276826345539) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 9150485880549023481910) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438094895) (lf 1130534361507938372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12684861589) (lf 3506557) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 138548935098396) (lf 1564861) (lf 1564861)) (node (lf 16711950551) (lf 1130484879457419272) (lf 16711950551) (lf 16711950551)) (node (lf 134705544077493) (lf 91268592222216) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637815463) (lf 878296495806578716) (lf 15637815463) (lf 15637815463)) (node (lf 12953575601) (lf 116561655005256) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 114358739402766) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 127554489745446) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 900827140072210486) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 819750794927980590) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 1044926383417786406) (lf 16712016103) (lf 16712016103))) (node (node (lf 5704687637) (lf 3539287) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 138551552344142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1107994370387132486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033958556) (lf 11677319203) (lf 15033958556) (lf 15033958556)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1130538755527983112) (lf 680011) (lf 680011)) (node (lf 113038991888536552793096246) (lf 130851011411976) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1044931881714614408) (lf 1134992876326379548) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412128261) (lf 15033172046) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 107762072190996) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 548871) (lf 3162371) (lf 9002947938064399990804) (lf 548871)) (node (lf 3154485291) (lf 810742501865848876) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 117661971955796) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 936833944576983060) (lf 1990887) (lf 1990887))) (node (node (lf 109960357789828) (lf 3211569) (lf 108863462883376) (lf 109960357789828)) (node (lf 11879702701) (lf 963870381587324982) (lf 11879702701) (lf 11879702701)) (node (lf 1053954476615417994) (lf 9297978763947629002798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803273) (lf 1130537658029604902) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339626117) (lf 3490139) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 1080980466318344259) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 1657386792661942320) (lf 1044949473161969744) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 11677581358) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 7231790286609372577804) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 11068316686594672459788) (lf 864786790463569966) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 98531217821735768159698950) (lf 138554572243056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 1130500273559961622) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 130854232637496) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 1008911876090257472) (lf 12282388627) (lf 12282388627)) (node (lf 14832738501) (lf 9371900848231422787630) (lf 14832738501) (lf 14832738501)) (node (lf 16980467885) (lf 1130537658700693552) (lf 16980467885) (lf 16980467885))) (node (node (lf 3691175943) (lf 3342697) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023607) (lf 1144031961552699459) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295802005) (lf 1144026463994495052) (lf 14295802005) (lf 14295802005)) (node (lf 16309182643) (lf 1099009161364930670) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 639043) (lf 15369412773) (lf 15369412773)) (node (lf 9298023808193998979228) (lf 131953475846196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957162926262) (lf 6051198666989325418510) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 135249997512726) (lf 10000375941)) (node (lf 61026184060967) (lf 1135002774548742190) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 7527172387765978988572) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 10403102742) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707908) (lf 3342663) (lf 114362497499206) (lf 918828892453707908)) (node (lf 99517816152213) (lf 963880284506996808) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 7896125296833490157620) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135035764260307116) (lf 1107986673805738040) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 153935386165256) (lf 3449251) (lf 153935386165256) (lf 153935386165256)) (node (lf 1116998273120780468) (lf 95667980976156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967038151) (lf 1135023662652096590) (lf 14967038151) (lf 14967038151)) (node (lf 139104664576181) (lf 7231790284410349322248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15503646887) (lf 16644333688) (lf 15503646887) (lf 15503646887)) (node (lf 17114325175) (lf 112163071557696) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 792718756098211854) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 91268994875406) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 131404458746023) (lf 1080971125033140276) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147913) (lf 7379508371979579588652) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1117004868713644108) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 9150503894947532996662) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192058031) (lf 13154607172) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 157234323701774) (lf 3441023) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 1130504670667014152) (lf 16711950537) (lf 16711950537)) (node (lf 9298262528114529304756) (lf 101164197019656) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879620745) (lf 864776894858919964) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 1130538755930636302) (lf 193520556818512) (lf 193520556818512)) (node (lf 14020088513050675216444) (lf 7305649324896429572116) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 135249863294996) (lf 1204357)) (node (lf 15772000427) (lf 107213927071788) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1071941933398343700) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3424565) (lf 134152230699056) (lf 11476770955)) (node (lf 16174686383) (lf 1116992774085738550) (lf 16174686383) (lf 16174686383)) (node (lf 42336231399437) (lf 7822320302841473335342) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 16845684774) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954848892909928580) (lf 3408225) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 1135023662652096579) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879364) (lf 9372081002112122585152) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194289) (lf 1130537660848177232) (lf 16175194289) (lf 16175194289))) (node (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 131953073193006) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1130485979237498892) (lf 2056403) (lf 2056403)) (node (lf 136905775308983) (lf 82472767504396) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 11611234469) (lf 900827139535339566) (lf 11611234469) (lf 11611234469)) (node (lf 1035945575462789314) (lf 139654889193596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2007269) (lf 1130511268676403222) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 3506497) (lf 9002902928456405270596) (lf 95118293049483)) (node (lf 1482805) (lf 1135012670153392192) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 7379517383576880857140) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175112365) (lf 16845766704) (lf 16175112365) (lf 16175112365))) (node (node (lf 100065692762246) (lf 3375473) (lf 100065692762246) (lf 100065692762246)) (node (lf 8120639541) (lf 1144037461594194016) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 9298113888429124780108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 15973179502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 105565330604086) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1130537656284774412) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393785) (lf 6789077437138304417806) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 61026049810471) (lf 864790095440904244) (lf 61026049810471) (lf 61026049810471)) (node (lf 12101532530700077023300) (lf 9150503880653881835548) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 792723704772952100) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723143) (lf 3391821) (lf 134153707094086) (lf 5301723143)) (node (lf 101716973625493) (lf 1117002671837872200) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 954862082686828596) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 891820488761327684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 1007677) (lf 109961632350236) (lf 1007677) (lf 1007677)) (node (lf 16577650839) (lf 85221547401228) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028021) (lf 6124994647185017716744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 123158187999296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778327) (lf 882790748645785614) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 7305793436785970806798) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 127554355527716) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 1135006073083625524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012101) (lf 7896107278036934131756) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 1130504672680280102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1144026468625399884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1080963973643878454) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374758) (lf 1130517868967493702) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1288081174635397134) (lf 100066497421366) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 136354475983048) (lf 1130512367248523272) (lf 136354475983048) (lf 136354475983048)) (node (lf 69827109511271) (lf 107761266884616) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 15637717129) (lf 954852741669879836) (lf 15637717129) (lf 15637717129)) (node (lf 1614019) (lf 117661435084876) (lf 1614019) (lf 1614019)) (node (lf 1843409) (lf 1130485979774369812) (lf 1843409) (lf 1843409)) (node (lf 2089087) (lf 96766955749396) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 8560027923010472411158) (lf 1204359)) (node (lf 1417261) (lf 1008900885470511148) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1107970730417373204) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 8560172056890246201400) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 1144014371850010678) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082885) (lf 9150485876150976970798) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925291) (lf 891809493645049904) (lf 1925291) (lf 1925291))) (node (node (lf 954862087519248516) (lf 3514795) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 1008923970718318659) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 1080973869248528456) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16174948529) (lf 16846028880) (lf 16174948529) (lf 16174948529))) (node (node (lf 10773132750418740527108) (lf 13423108168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559197) (lf 100067638165556) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 792718755963994124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323415) (lf 101164465455116) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 11879686285) (lf 107214061289518) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575395639430) (lf 7527082315773431414812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1130517865746268182) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3195205) (lf 9002947964452679057476) (lf 112710479093893)) (node (lf 64325255864357) (lf 1144019866924638272) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 7527136372163099492404) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980418765) (lf 1130512370469748792) (lf 16980418765) (lf 16980418765))) (node (node (lf 117659959222406) (lf 3277173) (lf 117659959222406) (lf 117659959222406)) (node (lf 136901614297269) (lf 1144046259834699888) (lf 136901614297269) (lf 136901614297269)) (node (lf 12617996332616565440534) (lf 9298122895628379537484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329300533) (lf 16375832692) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10847144912193109418018) (lf 14362894422) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341879) (lf 116560447045686) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 16845471756) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264484920) (lf 6789140487533087719438) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 8560081973902582349860) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 918833290969448500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512069) (lf 9298113862040845713436) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597698182) (lf 3359055) (lf 127557308317776) (lf 9597698182)) (node (lf 134702322458773) (lf 1144024264971190339) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226540220488) (lf 9150449851752004452406) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438324271) (lf 1044942876092203076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1279072875734867980) (lf 3416479) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 417835) (lf 117658213859356) (lf 417835) (lf 417835)) (node (lf 14430150857) (lf 130852286586990) (lf 14430150857) (lf 14430150857)) (node (lf 139104664461525) (lf 8559964864919107715080) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637733541) (lf 17047249022) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047669808) (lf 139650862661696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101321431) (lf 936833944174329870) (lf 15101321431) (lf 15101321431)) (node (lf 1007723) (lf 7674737325460087685134) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 8560181054193896308774) (lf 11208417415)) (node (lf 1450033) (lf 1144021519816441908) (lf 1450033) (lf 1450033)) (node (lf 14027399305) (lf 9298113870836938735660) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803303) (lf 1130512369261789222) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946329093) (lf 3424599) (lf 1946329093) (lf 1946329093)) (node (lf 93694038668630720082395158) (lf 136350381572174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 9371909859828724056118) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788341934) (lf 1130534361642156102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15033958556) (lf 11544059948) (lf 15033958556) (lf 15033958556)) (node (lf 2056363) (lf 136350985551916) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1130531058946473992) (lf 761931) (lf 761931)) (node (lf 69826975260759) (lf 8560226073697495678984) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637880969) (lf 963877533110681628) (lf 15637880969) (lf 15637880969)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1130494775867523092) (lf 942147) (lf 942147)) (node (lf 14093884496544365527102) (lf 7674728321559367811092) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 6789194535126662774806) (lf 1335435)) (node (lf 11068316686594672508964) (lf 1144008874291871788) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 47834058006599) (lf 136354475212896) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 3473723) (lf 108863999754296) (lf 24740957888517)) (node (lf 3691421747) (lf 900827140743299136) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 9150503890549486485550) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517099) (lf 1044931880975925296) (lf 16980517099) (lf 16980517099))) (node (node (lf 450583) (lf 3178857) (lf 450583) (lf 450583)) (node (lf 35737953558581) (lf 1117010363385823299) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 9150666034429723279432) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1108013062084804712) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148121765) (lf 13691543628) (lf 12148121765) (lf 12148121765)) (node (lf 16980091061) (lf 12080234548) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 891797947766325260) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 114358605185036) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 114359276273686) (lf 9463472261)) (node (lf 1433647) (lf 1008901984982138926) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 9297969746852769595420) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079))) (node (node (lf 918820095354028164) (lf 3162439) (lf 127556503011396) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 109956397858883) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 7822320306140008218676) (lf 1712209) (lf 1712209)) (node (lf 1135039063198040268) (lf 1130531062167699512) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 3825393673) (lf 3277175) (lf 3825393673) (lf 3825393673)) (node (lf 12953526453) (lf 1144052854756982908) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038389123694614) (lf 9298276018015710412876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 7231763262812585050120) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282355879) (lf 16107044899) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 136351656640566) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 1130485979371716622) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554745) (lf 8781388847497343172622) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 101166076067876) (lf 2617368583)) (node (lf 131403519221927) (lf 954870335466537012) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 783720898397323308) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1098968479434702884) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3211601) (lf 130857453863016) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 954875284275494988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 9371846809433940754486) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 1098986071620747332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684861581) (lf 3539325) (lf 12684861581) (lf 12684861581)) (node (lf 1548467) (lf 139648446742556) (lf 1548467) (lf 1548467)) (node (lf 16711868617) (lf 698140414741495816) (lf 16711868617) (lf 16711868617)) (node (lf 9298276040563618513108) (lf 96766150443016) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416508041) (lf 783715955829489692) (lf 12416508041) (lf 12416508041)) (node (lf 12953559217) (lf 117661166649416) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348688) (lf 1071941932995690510) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 127552879132686) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3457327) (lf 130853024677926) (lf 1122313)) (node (lf 62126769446957) (lf 918834390481076278) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302231115) (lf 7822239238048180518958) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1130531060959739942) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 139651063988302) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 1130538759688732742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1335331) (lf 11678277678) (lf 1335331) (lf 1335331)) (node (lf 4362575925) (lf 100067235512366) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 10402988040) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672243) (lf 134149546344456) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044936279761125512) (lf 1135014318951071772) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926090784102505085681668) (lf 16107044942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 882790749048438804) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678910) (lf 7674737328758622568468) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p39861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e649e8838a4c7153421a5261801e002c097525f801604c292ec64300c606ea92dc71d0f7e1e92217c3f1085d0b8e03a843285bf0b8c1af82dea4b343bc0b552578a9610ba09bc5830b020f1c4004133826e005c09952558f12469a62ac3af0b92472a3b4c0e302191d8e39c873318a91b263b485ff0ec51b1636485fd0d89494e4ad887b926a21ea928c6410ce1493e31c81aea49b0c3c18381fa8a3f147c2cb524b8e3a1d82180c6350ec10bfe18082ff06f549261e28310a48f038c0985245914a249a921c0e30225490608582dca47f1a4c363523d811a035291dc08d01811e9e38e87648f471e8c30387a6a473062c0e7c661039d470e1e091c2a46f25b4451c35b1166228a91ac2fb12ce22664a38898a467053c0a580bea46313ec394522f811a035a916c18d041a009a905c05b241548ae17681baa45308fc37952278032185a912c64f24470fa4211493787d2019c212486390c624b449b522185420dea90fc36306ea08f290ec04f021d486e0c5865d0c2d486602c805b20ed485e37b8826a3f3110c8fc5215848a2e1a909d21317561cc45d052138e661cd4607485f8102217c908c9511051222649e8888a41f19bc0dc92078dee247a471c90b11c522164a78884a3f347e49038080a41b47bc46e520b87d2108c904c081117e481e4a78826a40b082c13552039d8a0ad470a52018a1e47fe4ac88eb928e23aa8fec3ef08e2011420c51fb8c2e1f743918596a3f30fa40c18869117e06ec3ba8424a3ef11bc3474cd386520cc46694955875a0f4240dc9551036243c2f151f587060f4a4a2c9590f6a207640e8944a3e70e143f251f187ce10028f7c94f117d47b62c28595095506660c081988fcb1f443f251eb80d6021a8f4c26b0de5479e3e8838b0fc94796328868e8e3f1f7438f51e387ce18742238400a3c3082c1bd51df84560dea38fc71f0b2d477615a861f0072066a8edc75b0fd9031e071810e8187030c00680c6a397472c2f144078b6a101c25551d98fb6176c3cd8800a3af1ffc1828272a3ab0ed408f816aa3a70ee4068816ca3a31f6c3bf8800a32f0eb48cb47578eae1d1430b51cf871e1fa28e6c5e523970f548e4c915122e22ba8e3c7db078617644008659073216c43498116a38b17648df51c384160a2413851c18b36177a87dc5a921f546fe3ed83c3100546f629c91bba29e21528dcc4cb0d9e436208bc7d90fda1c743178616822304440078116a36f013c20a480d803a005c06b480b8012203440551b58d32121a21bc079086d161e3ed877f1002161c39451b38bca1fdc8d8d0ed121921064a38840886f0fc42a8865f086d46be1e48804a35b18ac20951ab8dfe18f433951a98c3e06628bcc3f122f1469e1e387fea34b14a42b551a3872e05d28d0c131003a035a8cfc17b0b6605ca8cec2a906f5466e1508312a32b465406a5199809e044a8cbc38507a9465600e8130a327253c48f519181c604d2402c7db100910c61f88430a31f0fbc0c48051004d24e631884a70825205640a8938a31b37846ef8596a317460449051898c72014420b5187921622ea8c2c12f2307007406a518192a2217a8bfc71d0f4945f615783468863153422e8430a2f719548b851798a9a117421a517781ca0dea8bac0e310cf013416b8112903320644334097829e025a8b9c3f1086145c61f88432a2df196c8b4c66304d921461f8916882130424428516d8d9609c225dc4bb22d7207c42b47e38fa21f8a87fc0d7003a04ba46cd0ff11b145a63318432a2cf062c0e7516581d204ba8b1c0e3025d04264b1890c820704240818026a2c305440ba515f87e210da8aed1510bc9456e1f88663086d137e2d784df0955456627c852e906b24f441a48d792c6235a8abc71d0ebd224e2d784aa9047208c449515592a222da479c96311e5454e423890e903f207c46c487992ae21e28a8d0f9121d23ee48b88faa29f207447b514d851a0f8a8a5c8bb121621928a4c88f128e21223ffc7db0ffd451e45b8951124145160a780d6a28709f45c151418e660e2c3f3513f8d261b02497c92f0e0d44f6447894712b144ee32c86eea273082c13651378ca61a3a89ac5fb0f4144ce303860d0ddd44c62fd85fd0ddd44be410895c92c319643d0492f92c2258c497512da226256c3838933903e24ca889c38d222544ae8768952a2470e24891512986360dbc13a5127831a063c1bd50eb8fa61b3c8755125a2162f8a881c7d122052096412889505f5448e3e885ad0e661f9a890d10907a5447e454884792ae211a88ec19f073608f2639c385070231ca88dc2bf115222364ab888ca2330fcc1fa8596a22f13c4289511589e214e2889c5ad0fd14446150910f84160e6c1bd510d8b5a0552885c27f16d1442687c88a8a20f03445ed5105904a23cc29c51038b5a1f9a880c6350831246642e86f7929e21a237ad0e707ad037637a86050ded036e06d801501b922c641188b09107208c4414809901224642fc50ff926a25a287ec25b12d221fe49a887e90fb258c43e50fb8e0e1fa4498c93121f3255c4aa50f782da43d645390f392c62142878c16d21df25ac42cc91710b143b64b18960a1d70ec42e887f721d30f54873c96112c6229a410c821109943965bb80a517e50f6626585c50bc90f5e1ec834907ad17a62d0838302a9179e2f485730bcd438e19283ab07ad) (ReplayFast.packedGroup 6 0x43ea889c3c723ad43fe3e8912c8847190c21149638c864c5a1d3c647074d255e038918492a301c48ca494f80e243fa251c3ef0945251e02a930c927f0bb496f493d80b24a5249ac3ef24e124b63e492c89253019c961491d87d249aa48dc06725c9245e0c091a8922b1f448e7490b8fb2476a484d1c72389241e31591f6833b06040ce41978302065a0cdc18103350ffe1f383fe880b0f9c20241bd830606f20dac183036910961f484248373060c0dc41b7830606da3f9c7d30fe51fe63e987f88feb1f4c3fa47f18fa61fc2482c7d1222522ce3e891408fcf1f443f3442787d2109a3f4c7d10fd11fde3e987f690b722cc42d484f9166213a44ec917113923be48b891491a7245c47748a5922e234a421c9171085205e4528816905f229441748139216204a462c90b118920ee485883a906f242c41b48d1926a2342465c9351195223e4a3888e8d23255c348487592ae21d2408c9571021233e4ab88ce913f258c44f489592c6225227bc92d09ed240e496893e91c324f4470483392a220ca403c94f100d1a4649486908bf324742fc4901923617e22bfc9090afd23fe481857e91cb24142bf489f91fe15fa44ec9070afd21d6480857e89ef239427b435b913e0d6a408c89d06b5082643a820880132044004480f901e0022403c8070011204e4098008902f205c00453258c9e019c2579222a647196c21752eb80c24baa94dc06725350c661f8831885c70fc4171524f8312493a918c7dd246148960339224a36b0fcc8da51d38ba6474a8dbc3ef236d10c603c843092730fbc49c51ad87de46b28bcc07922f103be0a680ee8e531f743944215831a08523fec7db0ff920063ed880090071f6c401448787e6121a0b1c14b02c506be0c481ae882b0fbc20a441b87de106a3f6c7d90fd910d61f88434855b063c156450587ea1412881c3912205105e1f7841688270fbc20953018cbe4c028ecc3c723b146261f79188a64301840338fb48947128c20b531f86de0da418953158df61bba0ddc64303064c540dd531d88b645c298dc06f22e14c6600e80bca57f1194955c06f241f196c8b851938c7e4c54936511188ca0fc42a5831891ef1a4c35f48698c8221a48c99250917f18c495f48a1878a4442426c84d06b6245c4504873914a21ca434c18307d221a445f81bb2556109245bc5310269142e02091ea8a1301a404344238306091c37f920e880719643498616880300ec1f4886b10e6254445288b7118e100420184250846142c28485cb08fe15fc47b8538a62f1ec49159315a40e19c28d0c06b23414ae693e866ea2ff1ef48bf4cd985de14cc66c52578cbe495a92dc90f11d3255c47447bf8f7e4ae2295c661060a496a28fc52b0a3d4c4e1f38402a5ef1f2497b52cf830606ea948c1830c864b3a1d3c18325d6095494841cf80ee062c18781ce82bf057c1d3527b830649ea988c5270ad94c3e29a857f11ef23dc4a38902a61b190c94a530b80ea457a984c61d0c7a1bfc3375299a53223a295cc71d0c6a4ae2983c23106f5456e03d915aa48b20bc922866ea60b4914417482d905a0a0c485888aa4c701e493153038a3a165a219c3f108654c061f880790aa210d2219c43908654b7e02c864d0f5e4b7a8d9c5c723654bfe0a892fd879a05ca97dc6210a1a1cf2495c93d125522164428282a5f3037c11f8282a5ab060c96a52f78a4a15b294bc62b252d4bd6439873d114a24ea94bc527252d226e4b1889b06b54ace32a92b2a52b060c94a52f38102193c1f4882f105a229448588c710e21094091929aa5e302ec08752ef8e3a1e7a976c6270d261c2c36152eb8c8e12dc91152e98c1a1bca973c39f05b14b96175929aa5c7010404352e187e219542338432a5bf48ac38d88bb8efa22ec43952dd8f1e0c5a96dc5290ae14b661ca823c88330fbc20c52d7a446230e069883911854b560dc8285110b221443452d386c209aa968c03f010d4b3e17581baa57f0fbc02592bea59b0cfc0b952cb8a9e0c1c09952c985a614a43b2522b830648aa963c15b02e5498e32a83f108c6498a962c6090c16009a961c3e905ea49ac94d9283a5062312960c3f10c4e012c22c92bf8952105a959c62b25654af60ad8047017d4aee3bf8616a3bf1c2c95748bb914a25023f5c6bf0d861fac8ef4815902a22ea95cc52d05a61d9295bc18300b248ae326922aa56b1a4c36152b388b21a3a958c3e70062100a957c6930de54ab638586510de54aae29892a985ca04d294bc3ef252d4a9e38586f2a54b49e435f52a3908e214a950c21306f5484690888b6a53f060c32682f503754a7632a83f108c610ca94bc04f252d4a6e0c1864f03754a664ab890f0bc14a5e2378418a52b09140dc5293847e037a948c8c5250606e2947c15b251b011c0634927924e21ca945c00b003618d42928418a513002c00b92878a4e043a942c7a30f4a19648e25283921621c2940c6590f52183437c45498a9215142cb527f8ce2488c93ed1ef123d49ee12381b8a4f318343af52778f421bac30b5275980230943678c2ca4e701ec42852718e3a18d430b526f8c6a14948fe510187de4402936c2f524b9249e45289270cd93e4e017802b1f2549ae3258533084949a6485882c8633197c0378434862f0c5c1b38318a47700fc91d51dd8302477292ec18324b9499e0c182ed0376481c339526590da)) (q (ReplayFast.packedGroup 6 0x4ba29bec63926f94e461bd938f8e420ab29c6c04b08293e9e22b8fa6a717187c9a553898c72014420d51b5812246d29c3c641088a00bc9c2c61f24894e0e34d82148bfb18342fe8764a5c3187c31e86ff25c24d2a9c0c02b00aa02029bfc54d08ae46a29bec0510831491692280808a8f151c2a08596a6f712248f8537988aa128a9bbc2cf02194dd630e9372a36f149c8db52b98c7a1bf425692b8a687013c9a144a38096128a9b9d31323e2168c278849511a2239293dc64924f54dc6324893ca6d30adc9b4536f80f245ea9b6c48926d718948f8535b8caa4d6a9b0c64900564d829b4c62303354cde3129336a6cf191c01584ad24154d961508314a6c717bc276536184aa4d7e040935da42e06e29adc45f05c54d6622c8416a6af047c5da53558e0611043374831900e20c4055535388763ef29a8c05f12324a529a7c5310bde15ba95cd2b924454d368f891470cdd4d2e01a821d03314cfe01d82b503354cd603182eb259d4cce2a69340a64f23ac47f5303807a10f40cd918b24a14b9615083c506294b868c089210cdd4b7e45e881903354b260ad8174a553010c04352918c4a06648a59312a513046c403527fa46e1fca93bc06f25c149c600e8112a4bb098406c523d84c248f28fcc6f720ca4a6c00e92a8a2ff193c0338247095a473a832c64f00ce1bdc94981b8a0a709a480ac65d22cd40469998fb88a47148c98144678cc2119a7e2c73f0c2d119e187917e86333f1423381e3063108c6118869720c93f0e1df83e291bb00dc24888dc91bf178c43a890e91bb135c46f88dd22aa47bc99a4319a0da0c6421c901120a611c48378061095e190491191ef123e40543818fc291870184975824b118547de15082d8a0b70c941425011a0220c6282bc2130c2d414e0ed84669f87415c829864124463f0c8f7905aa3af4834911452d8a5a106a8e3c24b170d467e320861d24fd464e30286bea0cf1a6c832c08f04291da61cb83930ed1418e32c91f6a0c317740bb505d82e6467c0b15059878e0dea82ac5dd02e933b608f8ceca0a317740bd504f8c621afa826c8470bd1412e0359246a093196c8af501780c64a42493c61d2325119e18c8439124e119c0fa90511f8a41b482c8fbd20d5249e493906e9f7b017c8fc49279f8a41b418c8fbd124e10e402e8465202e41248268703095e412a80bc319087241b43219059261a1c0c43886f7118a247c9929016924f3f1483683191f7a119421c8927209e41248268703095e0184825c641244647bc48f932b08e2412a827c43920da190c82784af238e415498684710dee418482dc91f2655413e836805f1fd2190c21c92cf25921bdc8e3891f202f11c499590609f871c0c82c4fbd863210e483681f11f86405c7de904f20ba416c2329066a0b712bc97750179f8a3f0c18c906d20a207c482f805d08724a4443888c5264a4046232906a9f873f1480c831908723f0c828905b00be41b48088fe9259d40569959064a02321c4462932520d53f0e2328318926b1a4c49a4fc1895e2f6a082c10501dd3efe30d87b30ce13ee601b92769f6f0efc1f1835f06213ed631093129f5b048c2124fa78a4e1062493d015095e404218cc3191f7640640908bde89b318742114319a0da136418c8fb500da46a40f1932686333eec26c8fad20da0c6499f8fb9252e3e9c0fb813d1f6d0c669938fbd25be01bc18c93290c8649bc7e18fbf1f820bd43d686fd0c36249c92e44d989b2078c26c806d235241b4835844120dd3f9e1ae831a901f203c0694f95808a3e46315841689b3414426c81f720be41b49a0906b095e3eec80c805d269641aa26cd34120da3f9c7dd90171f2a07c402e92e5048a416c0dc886d11c222249388045010e00548eb80891f22418c96a8283079a085c0608489019a05ec2ee84d8a3af416c8eb84af20d5416e321864f20cd3f9e8268441209d3e56836934124e249bc0228fbb010e416c80b82eb24e23f9c9448f949fcf416c09e8fe6a513005c29392890226057415082da9f2b04845dc4f919f2a11047c851d7848a475a9a5c64f123621c44628121084d49ae022901380de021a808d01100be40549359012a5df0bac96447bb8ca61eec9775349973e30041968bc8907317c48f8480f9072203a9a3c8e1117119d613f90ea8ce719d42f88672a68b0384019808910154d0e2969100a68301bc8b9512d8f6244b299fc06f23294cf624280969cb3395c72c8596a02f405c2209014a2530f14894533b86de0c6a99cc81310e14cde24891f0a66b47c42f892229f7701ac8f5800f02613ee67dd843b1f714cce8a3932aa4e349c4833844720c14cc6879816aa65f1904911530d80be4c32996c6430371238e4718924a657187433753298cb610d282dd05d0882416a993cfbd08823eea98bc7ad0cd9418e97291c70e0610ec45f9062a5cb41542209056a5bf3ef42238fb889b7483426d52c9a44a4b0e941929aa4ef12448f15271888210ec831526b8c9e09148e7d1cf2449499e3188416a4cb1a143e087c50e52185a834d1db1f7612c483451f9a64a193c12291cea3ef44cc3cf51e5a26247928edc4af095a3efa8ebc0d324ca06e28e7c8c710e606e28e3d0550e06419a7f4c2e502653f9e7f484411fcd46a63318434a32b195421a47eb8c5e1faa8c2c64d23f1450632c9276a25b190c93350fb8fa2) (q (ReplayFast.packedGroup 6 0x66c9ce8d93031654343378d9b0c7a18fc22b8da929ea152c994550d8df619cc3d582af1b2200bc30f83630b0a4c4c984932b0a0e1cd46d4863b0c7e36b434994f5022e1b22a83c08100ae541aa85d50507e205340a78189004e0134a84cd870276541ea748d8caa0b05340a78d9f2a02190402d918f1b3600c4a81d4ab265554066c88d9f270f016c9c354ffa28a1174756837506c60dac1b88271170652943319167235245e42a5831503a60ce411e8bc504f22da2a7ec067084553ee04488c3896e230a8afc54b22bd14ae2a5852aa9f345146e754f7894251baa7acdb11cc64e84970805900aa3cac74494bd1bc953ce02c8080a9e3016c2124f3b829a052c026810e9e5f3cdc79d862f0e3a3cbc74694ef8d26486aa76c3e302e553ae31894e2a9d305342a68130a9cf187430f8e9300a2393aa72c63108d2538e2508416a9c31b04a6fd4c30fd953763a687eca9b70bb452652c5829a053c96254d98c0a1b1aa6bc6270e2611d434754d588de0d8c2c287130942530c3f686c4a9a712445b554d1811202aaa67c43b1ad953360a585ef02e9530e31494c2a99745146ed54c986063ad2a63c65b08ba45c2a62c439089a4e64778539f9ba64e7c73a54c38f8a1a3aa60d1f1297f484404054bd829e4e7aa5dd181110d52e68a28270a96f38b475894b586064982a59ce0302823ad2a58c04f1be252be0a681410276394470f8303025d52b62e4834ca9574c1404054a984960a0aa53c0df23195296a52824b048a3a02a52c5950b1616142c88dc3048e4632a51c14f01bd528673882451b9d527e2579494a93b485c040549b875e0f4aa4cc6f3292f45141355495a28a360aa49c12102d1242e2db839f121552460528156a91f1a843568616a91b130c2ce80a502ae4ee4a3e548b8b7e519c39f947aa913226445554878fbe1a642cb5485831a062c13554838b424f42a40c2d728c551fe1088270a8fb167424a547b8d561a7c30b54798e8e1d6430b54778b8e4efc8d885e2a8eb181c2fd8764a77f0edc9df54738212179aa38c6352686106405b8162869b05b4113c1090bc50886113834d044151ae147946a9eef42d47bb843f218551be38692b4a8db16e43a69466a8d706fc13751ff8b4a1ce43f391ff222d51a634a8486a8cf0e943f651b5a36a165aa2dc38104f2516aa32c60d0ecd518e31b81ae891715f42458510a8c30f24a2fc78704e7176c400426f84e60da4137545d8b3a457448a545b840e088aa2cc4f1113d515e0df8316a8ab1ba4a234cafa8aa330c1938caea8ab0cb418f8cdca8a706fca28d31f04d94f763fa93c927b9513e13f944d898a505a9eec32d27b9512e458857ea8931764a23c3c9100551164688856a1fb1b7487e87f8a887167c45954418a0203baa1fd30123520c4aa08d41112b150f6368943b877a17543fb48838bb646fa12dc25b110612f29edc0f127b550e6427895f284150de3f693958c5e4e5436154358b521fa291bc7d30ee60a7c91b87f4a8671c8c28254318e4a4e9aa17c771285b2514881542b8f6a4f243fa516d819245b2a14c74f05b52206440825aa84f1e2440054259022225c17b488190b222023f9c6d10fe54efe2e393bea847081c13d8222a84316a43f343578b52245215ec35704320af2a0fc351057d50763448202892b11fc24a541b8e9e1fb2a0cc62f2569505e1d886cf0ba224baa0ac19103f9504e2bc8512a82323ac289540f8f261e64351c6af0d46185aa06c3b127c717349f1540b87621fd29f3c5d127cd4f2e4af93caa8130e2c39c87e6a7db16c41d185d9078e200440186a727d9501e2e983bd27cd50160cf82d8a8071b443fb540185420b729ffc63108314ff63b58119062d4fee2ea93c0a77716943da93bb0fcd4fe688487e8a7ef0e8c9fac5b10fd922964528492a7e711fc24953f183620be289ec38b227a1f9a9f7c89910a94fb632c8116a7d743b43fb53e9909e23c24a6c8b112994f9e36787f6a7cb43e43f353e38ee21fd20b7c5d301a205ba9f0c3910b5a1fa29efc19f05b54f7639a87b4a7b71cac16e53d988fe12f2497c92f0fed4f5e8b584bca1e30ef487887f4a7ab197c21748d991b212e29e9c6dd0fed4f4607c8154a27b44f415f53cfa1f222ca9e6c5a50e621f9a9e5c73122054f2640e8966913b22744b553c791d6143a28dc51b0b2d4f163bc87f4a787048c17d53c1876e4efe3b987f4a77b0acc44d4159870e168c05280ff02b1236e0d8826c9107220c46d53bb903a25629dcc8d110954ede47d896a914b22944ae53b592b220743dc53b3890e165a9d8c95b11a2125280dc23d041e1afa7adc5290d91348e08c876b062931d60df826a98a731d469180a518a53d4e03c91729e9f406c7a9806700ca3d3a7a9d01b1eb6018c7a9501b80ae016402d901aa75f18949a553ad81c6463a9d5c64f03714ea642f934aa74f03941565383a7060dea8c1c7ab0ce504e6038918302714e960388130a747048c94d53a1805e217c9c5539f84d2037a1adc64300b24cb4967829f0766096c43f835aa73b190c30f87030cdd4e6e2ec8800a73301d49074fb58a1a3ed2200c2e508024b3a472c81f11c94e5e31c846909454e563068764a72702240da8877824a202a128c61f005e190c02a8829104e460437b89170336251c99692cf053e0e1c1268251113621dc11152e98c0e) (ReplayFast.packedGroup 6 0x378a8b4c647241539466cc8eb51d62394402d86252751457e23a87130c4e1b0c30294c29adb1c4c31384a10d861814a6a4d5b866e0b72565c919037121866ad88610d261c3431386c10ca22b2c21c8d5986c61614a6f4c33805e00ac6c84acb8d261c346ac81e108ea1a4c38686270d8235640c586511d5a0d8c2c2868f0fda1b041b1836b0e7e0f8c30b8a0d153e09fc56548619ab653dc25e8ead1b4e35d476b802b10c2396c9d7862510ca49a461993a9270201646ed94bd1cf930ce21c843f241e3bc2430cd7510c230cc31d865b0cba486473e8081104e45147864c338d261c346198d6d00aa52f46ed4d6d8c6651bc24486930e1a53dc76b858b06d60204414882722aa47bc8f885f10c423c74a638ef129e214c437786f3100206fc38e8d6d0f493e4e02694809e1b1bdc49e8dda9ab712f46ad8f229adb0d8c2c287bd1e3a1fb431086bf091253026b1c6510ddd356e1b18375047a075c38686931ab31944619c37506d65262430c14f029a463c21c920f1afe3b9c21f8f00897b0dd40a68363029e12f461988611ab2463c11e94f69ab310e49078d59089611144724d599ada10f46b4486198661a4c25e84391d5a0dd40a6836306e216440a7905307de18c48c7823d1e1a35646b18d71043a00d49c5844110c235b441a865b27324ca46ad854b29a225dc244861708261b1c3a287289e1b0d8c1ba814f029a12f4829918f047a30cc21c8ead089a11146d18f9320da3bb40c0821d27164e64994885d1bae15344bc808900aa4a2471a4c33897a05340a78c331e1a463c829d0530896113476950539ae2111c6b44f0d986612f47568d7f029a053c225844d088a3b4c6d18f0920da3bb41f786ff043a4e2c43088890506091c73c818b26fe009c71a804f1aa304ec7034c33897a10e47568c331afe112c2228d511b36367c25091b72a1135460e786672a01073e2ca858b0b0a164472c8ecf1dea087430f938b0c625394250804f08261bfc31e88612302380c292888912423be4141813b0cda1eb411f82471c623bf40e78e74986712f46bf814f029a463c2258ee695930dd41b5814f01be45a417144bd9d5a05340a78d7f1592414c8c7915f005612f46198d510c82016c0408829104e49a48aa91ef124a53c4298914519263b6c30e93130ce2141c2f787ab0ad5324e98492eb1b9d30ce25e8ac91e1a0fc425f8ead06ea052c2c5836b029e117492b9171100a198c13680df294a17bc6468c9b1926325461987d30d9e0ef42d091b2a2f3015402b91791b793546015814f029a463c77a8ecf26121874490892522aa49a498980810a0e016402b8f3b1cea38c4701812f0282532225ecac9097a3542a58c6f7128d3546a638f0091cb531c76744bda0a6053c0a6918f1dce35fc7568ac920a6457c01586412416016c040882723de53c42e59269124a1bdc41491550d9618cc25f8f0d0c3a4c4c8f886710a0e168c2788489091e451425e89470d261afc746865d0dde1b0c3d5837506c6162c1b585850fda200438e911d0ec912f625e8d5111c9457e0a7814d231e366c01894b11b52531c8af8d9f0c82016c90494f0a9633ab437f950aa2bf00c425f94c722be367a829cac9097e3ab46bf837506c608f4a5886ff20a636446d4802f298e367c320805b0102209c8f794f122be366ca7bc63129ed457e02d86411a9e482c04085cb105245148aa8d8309664dd2829cead159235fc8af905300b64e8473254b195923ab46bf8667296200aca7f905308ba540642881fca9ff190402d9387010249a4492866f2656186430d8e551cbe11a425094f58a4a104aa58d50122bf531ca7f4ac99d5a35fc5648da30e065414a858d910c3e00bca839269124a19bc31d863f22be53d2564cead1afe2b24a58950f2a0552c62ca8585029e0534564918f095618cc0c48f0d07e2009ca58869303421b0aa87c7031e29543611f94a2a9633ab46bf8ac929621c0ca8c54b1829e05348c78f091da61bfca894ac99d5a35fca86905315924e2c97088652a1e49a438195111e112b267568d7f2a1a414c1f88f0d0cce05340a7906d0e06548472e863d2022395422b8ac9004e52c40fe55219d5a41b43818d7f2a1a414c7869511105245547dc8e5508ae2f8aa86c02b0c82016c90593a12a413c367568d7f0df65334a86802b1e1a540c8298641270e482ca90d06d095e547e8a28dc0a0a7199c2ca858b0b0a164472c93a125c2016402a80571dea39d46e98e3120a60c0c101551d9d9e4e1c72a55038056199c2ca814d0b0a053c8c784ab08f6540c7678ed30c82482ca7cc4af29f1540e015951d1dda190402d9502aa3b06240a6814b029e12448088abb188e190401381a5009a32ec07c8e029e1b3ab46bf94cd2a1a199c7868718aa37026c403551987e205340a78189231e009c02695132a2f37fca74813b1c59545630686c6aa270fc4a8a892122aa544c7dc813b29d238d2a8ad309265618ec31f915f1e553c3637d950f07e200ac0a6814f0d26196ca88882924d245544928e65031218cc8c795130c2e3b9c7dc932b1f6a18fc786871d1e21544e0a6814f0312463c013804d1c0e3ee46ff551180564e04040805900ae53a471094bd1b79543e10e938b2742218402a805711120a0c11f94e9294636f2a86c6fb1b4654141f8950b1b22187c0179507105249a48aa9181124a)))) (q (q (ReplayFast.packedGroup 6 0x3c52053c64f241500166bf8c53015a2144623800501361244a4f8d9e813753e47674005815a35fc6298c47098a13047568433091212f4428809b0b2a0dd40a683630b160dac2c28591029e0fbc8c7823d25da29644168e591dea087449e84b1110e222c6e98833230249a406f8197010209b4002818b014e009c07c804f1c0520b62ca858b0b0a16440a7805b095a12bc72e918d043a037c040823f1059296652c8d9e98a705340a78c33231e457a623cd7f10a2311c6cf84431d5a10cc0568489097a026c31383630b0a482c31d86470c9e192c6d48d931b621a4c385818b0d7e26a408b4c47815a12447738d7f00563ab421980ad091212f4428809b06ea05341b1814b029e463c11e92ed188e314c38084cf1cba3bd402d920b0be24ea2623c48925da053c0a6918f0c4e16542c585850b22311c72c8ef5043a24f4443868b2302104c9a585251cd9311e0a7814d231e110c623821d1cc9311e3458c6c815b02b46bf42818c4e311a056cead097a10cc428809b0c4e16541ba814d06c6162c2c28591029e0a0421c84430892367c7679297231e380c11e8e59043a02b449e8ef5188f1a4c38586511ab21b0249ec14f0e0252a414192931ba502b601588871066460405680f9032d0a067568433097a214404d8281127a367a52cc4ad1b5124f602d814d029e24f46c8918f22be366c040882922aa47c42f8949f241524f602d86271d5a0dd41b18191005e08f40408829104e20ac8aa91ef11c24dac6cd92f91b521a4c38592ed0d82531c6c9932529290a0675684bd0866214404d859506ea0d8c2c2802b0502064449e823d14b212ac76792ed26ce3b6a52ccc4705020d8c1ba8191047a2dac1f7836306ea064411e814d029e29644bb80269cdb188c77c4a5986c60dd40c8823d08162da2140cead086612f4428809b0b2a0dd41b1858b0b0a1644140823d1cb2016c015862726ce020472e88270d261c2c97691ef29910a06623802b1d5a10cc25e8851013616540a68585029e463c2558a5903ae07b473a8eb500b202044148827105620cc37b888929a249ec1404a598056016c904805b0b2a10cc2c2814f029a463c2558c4700563ab425e8851013639b40409367105220ac419888929a20a060eb8189029a053ca4c86930e16194497686f30342067c11f802714b20a0455d832d0d1a2ba2a4cc59506ea162c1b585850b22053c13694a6a5f31c0425684d69cdb075c0f68e6d264a45146e54c47a5f2209c8f786f710523ab410e8217086612f4428809b0c4e311ca4c936729823974349870b25da532636091ed298e3934992951ea98f0fbc328814d06c616140a7818b2436009c2058ac90d1d53069b39155042e00ac2ca814d0b1616142c8814f231e12ac9768edb23e217c490584af297345148c65499843a085c2ca814d0b0a053c72b918f09564bb477a927b26ff075c73a4c479d5a10cc25e8851188e026a97ccead043a10cc25e885101362ae4623c05b00b239d40eb8e56957300ac04040f59cba07b4760409b8b2a05340a58585029e369c6ba8f071de200ac22183e900b64be49bf821d1cb606248c784ab08f63b5c6238ab91576026c013804d1c1603d4405c829010103d68aa880b01ea0ffa9bfcda71aea3c1c77892f900b6110c0158081105220cca6894caa5f3016c221802b029a053c2488ed7231e396c10e8081275220ac2f88889241612bc26292f91bb5214625e8851253a35d4a4c814f029a0fc40c58027009e382c09d937f1c71526675684bd08664a746ba88511dae053c0a683f10316009c0148da71e0e24f472d804d1c16074c0a08ebc927b112449e5337829605da90bc081242e49ea6b6ce79089239c2618cf0908923b6a428d29d10a12b2639f87ec90c300ac4308e791ce2393449ed3af22964cda430c02b00b20204414882723021bdc93d8e5d275e3b6a428c433097a3ab40a6814f1b4e35d47838e7d29320164015849108920204414882722aa1bdc8f885f1127a06e4a868dda886712f475688611ada369c78c8d75005630c442894b91cfa016493d886b10e24604934808108722b246ed8433258a013c0268ed7275e396aa5cc3f1029a053c0c58663004e013c0268ed71cb64ebc4329269299610ce219938090a330c46b6814d029e1174428918f2a01214675684bd1ada35d4618886108ba2b246d38ddb1e32382c76b94b910a239f2a5cc3e701120154015818324f621ac405843101c238e2618c4bd1ada21841ba836b1de252e461854b5829a052c0269376a94752d471c4c31897a35b46ba88611e32369c756814f2946062c6188ed7087e5302618cead1b4e0dd40a68363029e0fbc318918f0942009c11e804f18d230c2a60d4fb01be376a634c46929e930c67058e5b043a060402d83e900560d8c0a583711e3a0b8431182bb269631a461880f310ba027440354a390c212f46b68f190c8e35d402d8ead1b4e00ac0a6814f1cfa091c0dc887124d2020421f94999dae463c0fe546f9b263a0473a94fb1b8535b643091451d5a0dd41b58271029e05341b18d6d047a06240d081d7004e52944c1536384da528a8afc02b0062366a6b6d15f1ada1c4c9b14d6d9ada165426f9328a5134a24a378b6704f62f42a37c27904fa2dd2994c14b02e9457e38983630b0a1b148af87eca5132e3c5b0827f1701486677c8f2725d6) (q (ReplayFast.packedGroup 6 0x1dc25a802b0102482c413926923de24946cd8dc71a9e47fc6ef94e51925353e03b8dbd0d96353a6cdc00500ee12dc7238d4f80a624740d886410036353c0e98eca9a9f3efc79744b58c8211146a78d83252620a4413915523de488c21284b3096a12bc6d194e522be4dd46cd52939b1a4e047f4c13f1b31395e22280050016395c8af802b1b2e360c6c98fbd29ca368a72bc07f000a01f4320844500a6020441386f723de10942988e571fd2370a72bc4450c8200140298081104e47bc21285310dee0dac1ba826b00fe01f472b8e691fd33fa494d4e578c82111490584af0b160dac986946f1cf21a4c38694c0986718748f8493d83821bca49ac0ab000a014c1ba836b1866073c0408829230224f449a81c104d524f67788e9701be245c72b4935800a01fc0fe81c900a630cc05581cf0102209c8f789350c82482c49e9361270e378c9d086ff1b5124f634986f30df61c349c3893d20d924d6002807f03fa072403b8053186602ac0e78081104e47bc414918100323a7c72d8da71bb638e49d793a929f6247476b86231e323c7c49a8f1c839f487c002800b2526073ca53c44526e34dc42218f06839f10e47788d9f089a112c7768ecf29ee073a9b8c445087e539476b53619b824bac72e4de3a5263a5c6e38e9f1d4618f426cc4b7241502ae002807f00f602ac0fe445588aa53aa214c64924f606e412a8dc681570dac002807506ea01ec135807900a6002c03f8201015620cc62384291d463a4c7348dc71d3e365c2259360885310a46f18ddf1bb6370c26c8dce9bc74e0441392690dee24946a8894726e23c626a8ce7d1d024c247384c4788aa538a419c6930cb61c3437944298872538c214844b1c5a52d409d8dfe815701fc002807b04020dac03a837504d601e40058ead015610e403f8429089a414c71a93ff0a4e3542214ce39296a04ec70540ab80ea01e403d80530156369c71c8ddb1cfa28cca5340ab8016014c03d807900ea049405594a517062e1c2148b8b106604846de4833a70212c441394b11d0104966eb8e351b4639e49c0802b0112091409240ab80321a4c319801b0cb6185c03a807900f6014c38180ab1b8636f46c186430056020441392690dee2494936866f1bca186c38e8de2815701ec029800b270220a4413915510661bdc9868d93005602247dc8e710c66002c0a58c470156122422b9188a70302049c08a34a2bb45743f454e389424622a6fd46f1cd1535638794d4a9a7052c0a794d2a9ab197412f92aea9a708dc05e54c9894a48ca38ac7150c4e1b0aa63c3630b0a1b14361862f0fd953160a6814f0c1e184401354c181ba2004a5dc6590de552a6020810ea94f00ac9c08089024b049441354a196c602945ce4c698c6a31a2a4fc14d029e062c03d8026a92b189401e885f90be06629bbc26101b504960c186f7037206d42fa8125100d4d8e226864327094c861228b84a63b17540b652f98886531296bce9b1e1249ec73c52d59d3612b474b52cda3a64ab687a83d2a5273a7c2228e96a50f376c2208dd2a42b47fc25884af1de948262588da8a1cb43945ad51ff8b2a162c2c285911bae46342568dd2a3b705340a592869df3052c0b94e6d8baa4fec87791d49b234e2ca5d828298bf17bc0bb4c5388864d9a442c247110a49ea623c217157b4b340d74a59a5fa4b5251bc4af170d28d60a6814b005a30cc9bb8d86911700f4312888b275d282e8838b82800b052c0ba85ef000911b6318804508da538a445d14b23e102b622084471d9d001600280ad06c6052c1b581df29d9214676784ad1db520b607e91fe815b451405640df8b2a162c2c285911b3e087472c40ad86c60dd4428823d015a0014756836b04d6222c06f94a5086620b410e8a33271621948c38a0b1f725282505c977141528ce6ed82451cf920b672682451b8110ce34992ac81bf3ab4445836b06ea09ac219836310a208f4002814b01be182c50289df043a029472b8a31263a47b206fc0ad06d60dd41358433000a16540a68585029e282c25580df105a009a505c14d029e0fbc022802691170dac1ba826b086602b40028ead1b3e364c6c1824507e205340a7882d12fe009a416c5950b0a01142558b85170e13040428b82886702b4756837506d6451413584331b26360c257921488670dac1ba914504d61654219836310a208f405680051d5a16144168a0b0956222c519821d29a528ce72693211b82193c2578089048a4b5a505c36b06ea09ac416814d029e0114013847114162af410e893d895e3702416c14d029e10ec4458045258a009c308882d254e52945028a35043a476a445ce551b9e39c410e84af048a317a443cbd9169e02945b4482d86c60dc421c844127fe396c2928527043a3c7470582e10576281a25ec37506d64d8a219d1450c1e0d8c1ba8851047a18042ca858507de12ac36186fb015a3ab41b5826b086612f4a5292ed1059214605680051d5a16541ba814d06d616140a78189231e010c25592c5004e037c8a2826b086612f4a5292af0df61c2c416c82d1cfa370c7388441095e018446e482d8c9e09146e7843b2022376a25eca33146e12442578dce8867364c6c184af048a28da06fc3f11b3e3b3c24889a2815b451473c8da3000a3ab41ba814d06c60dac0a7826b1bae09144c1897f004e010c11e906d043a2d82002c433000a) (ReplayFast.packedGroup 6 0x624726480980020fc4a4f807f28291efe91980aa896b00041f880ab00fe00a4018802f005a527c0e78457117d073e72a8dff0c6608ec0d782cf04010006055814b029e000434984b5039e00a4018802f005a230c38187bf095228d23dfc14b029e031411d8e551be218c4293841a839f052c0a788090f7e02fca6480bd126a085c11d88bd039e41b249ac4891866000a3dfc8090f7e20a4040805312691efe38180990b2a052c2c585850b22053c8aa91811aa62af48f18489018a085c11d89170f7e39626a9c5950296162c2c28591029e18c4254841b018a149410b823b122e396472f805b0c82186c040930526a92af60a5814f146b5474405c23b01792026005804b009228d44048489101645546198ecf000639543819386946b0124025800b013216542c585850b22085c40591552302245c72c87bf1ca9202e4058935829e016c02c8055273d20260a580c28fab03f40cd47bf8c3a0f9c02d86410102482c413926923de24942128abd0faa1f5c6a98181101112d60a5814f1d2e016c32084b5010220a49349155230224943df8851018a539c33786fb298d214624484a509523a6c8f18e928f7f085c11d89171c9d12d60a5814f10a1073e40c8916800302ac0a6814b039e062c25a8001126a3bd431e86ff0f7e4c2430e8921124a455493493130102141c02980571c6204bc1818eb502824a3470147bf829a053c76783ef0096009c3df8053270924d604c814b029e016c320920b010220a4413926922aa46048f78925084a28d46ab8d93157a3b6c49a84a9122e085c0624abd8b96190430e9355157a47c26c9cd570b96190404c804b00923b6c72e861d26d64d5455ec47f26e528d637f84ad2612230c02580492a39230e9198003894a12a47694001831605340a5814f000200a40018031005e00b449a86ff0f7e230c4958073004e0fbca8e8dff047652040628edf094a186c95c8ed28f7f16540a5858b0b0a16440a78e590f7e3b3a49ac14b029e3b6c3df8e5c9257052c0a78dcf0f7e370225ac1cf0156052c0a784b51bc621460148850896b01cc8a241cf86ea0dac13681cf00b212d474b8ea3074e036c6e34851806200bc7498e4f0f7f12a436fc23b018917ce0059144896b073c02c837506d609b40558099096a355c2f9800b005201240408e5d04a252622f9d4c9096a3bd42ca858b0b0a16447848fbd01b6463225ac64300b2052c0a782470dfe49ec211888510da21c42f9861d042e24ac93486df010200a406284a50952214476941cf815601fc0a5814f1cd239d4740805b0dfe4e1c72686330476012410081af018a0b442528e851cf2186c95c40ab800a002c02980ab096a01cc51a81cf0f7e39a46c98e751d0200ac9b380811cf249a449294e51aa11efe00284b500e628d405581cf126a01c455e915f005600b46cb8d9f1b1a366c6d48d8729fa04fc30d8d990f7e36b255ec643000a014c0058081104e49a437b8925265a2af41238e9724164b5436994e526563a4a55ec00500a6190c04088270dee4b3c17291ef06d601c42c58ef51c7a24a4212813f1e5614c476087c310061e8a49ac00500a63a7c6d38e7d1e3200ac90b41cf800a002c0e7893526e23bc249ac445126928d6a668a350d26001425a807100e602ac55e8ec71b623bc473e8e39125252ec78f4db1815612d455e800500a6002c6d8887124d202048af802b005a476c6c34db1815612d451a8abd1d8e1a4c002807100e64abca5d8db11cea38c49368efc9b63001425a807100e6014c0058d9b1b6200ac040882723de38943818e791c6a24a47884e259c4a24747544ec7800a01c40398053047e3b1c7788e751dda3ccc9964ec7800a014c1f48ec71b4e39f4015864f26bd3b1e002805300fe052c7638f33265a39a46c98e2127421c0c0158e4d137e2d640408201104e20aca5a88891bea0a0c070951a9e670014029814b10da21c44449269010200ac6cb81730e060f341424ec79b4639e4015949d26592af697c8f07088a3bb251ac693000a12d403880730156014c005870d1d8e3ccc7808a35047e1ba4a53800500a602ac25a807300e21bec78085ff157a369c6c98d9b0c824cb438e86f71b5a247c30d866e957b1bec00284b500e602ac029807f0b2a052c2c2802b0102209c41586f7111207f455e84ab08f62f645a780a505063a7c9968e68957b001425a80730192002c03f8abd23122f6c5f482010ba61ad41de81af02da0cd41a1885917622f944b593fa957b001425a8073001601fc0a582011f5a4e2435a8abc9f5b15849944f33800a12d40398019003601fc30b863303f93b1e38686fb0cb236c47788d9f1cea38c47768efd00561134a4e926c9b63366c0158db126e239f471c89291e3d36c631d8445270e0204413926923de2494339866f26561eac30d8db11c4238d48c28e429b6324747318ee31e6604fc2928ec705a251d26cdcda71b1a364c6d88445125128d600284b500e2002c6cd802b1b1a04fc51a8d989b37001402980ab096a01cc0388f010016366c9b88e7d25e638e2797c6f723de395e7d6929a9b37181c37d8693000a014c2c5836b088a19040409269124a1be433788010c361c7479b44b5815612d47804d4f822e162c1b588009927441c0e08b82926b113477684390896538c76744b5926a02ac002805300163c8c22286411cae))) (q (ReplayFast.packedGroup 6 0x4428846b126a01cc03892d70be647bc37b805b1d0238f43278e56926b1074002892b192647fc5ed446b80020014428805b0102209c37b8ead00521c4c142846b1256195c02d8081104e47bc0eb93611052460420e81e11ca24da4a61921892571074a6f94a5275511ae002837506d601cc23540a7814e482c3238e8090a3006400d86270d261c2c32886170d1e1bbc3eac58b06d6474226cc14b029e02fc05e8489042e08ec7278625097b47c48a5819888d709b406d428588d653aa055c7cb047607e2014cead001600140238029000202ac25e82850faa21440f094b3125605040058005008e00a470784d91b7124ae7608dcb09b3191c26c48e59052209c8c091ef244617c432381991cb92146005922f000917ce2569168850b000425e86570016001431386930e160a1225ec5f30156002c00280010c4e21440058005009639c473a843f00523a0425e864709b2370a41cc58b06d6200a2f9c0ab0016001400086270faa17cc41c88518d261c2c328828590a20a12461c64f239d2146349801100260d8c2c28d4f0ddd20e60d88029001612f44048dd31bae45fc6ef480980b206c404088270dee47bc93d92d7264a3bd22f9c00b000a11d42f947d58016001402584390f7f17cc3d3c7a7087e112477647a79d9e110c76945f38e26129427444b5a4f606e43268f2a850b1afc05c86c0815702ac00042518c4a4cfa0e7c0fd01f62d22055c00b2539000603f80ab000210e445f81cf088a112c8298ecf2992002c0239516839f00040558439117e3b5c2248f07299210fc778800b008e382c09d94e91c71000605580011d3e073c76b8031050a39f425a8ef104a2193c02c80810be63c34413425180020a1473e80590156073c76b803100fe09440408e5b105218cc11d81af22aa080416782d11c163ed478e44b580020a1473e805901563a7c0e78ed70062052c0a784b5001601d41288ddb0102396c41488270476455437b80c5252a14ae2448838896b0fc400080ab029a053c25a8e5b0312012401344b581560a140008e7d00b2073c76b8031010220a48c091550c4a0944989819b008e03f47054285800202ac14283f1293e011c7058141096a3af402b94a2896b000405581cf1dae0a141f8949f0092396c31280471c1601ec0188081105245548c087d526250a160a5814f1de20a1472d823b009202f21adc4af24150a1602d81cf1dae09440238e0b0c4a016c0188081028220a44138ebd22aa46048f793131f6a066c2838f1d055e18bc3e487650e3a3c7c48e94a284a3073c76b86250062052c0a78081292a20a410b915526f603120e7c04b000712a49194001815601fc0a5814f00020fc41288285005200c4017802d293e000c0e780c50f7e08ec836428584a20004055828506b612d43d3835b07e21074a4f804b11ca3b4a25ac0ab00020a141f884b5293e012c02380491d263b6c37f8808896b02ac0008251050a0d6c0a6814f0a56463c3df906d1e123a6c73c861f096914ae738914500b214ac04047bf8c624de2295ce93294a14aa1adc003001648ca142c251000202ac1ad82850016014c03a94c91d36214473c428586b6094400082850f4f1e9c73c80590f7e1e9c8a288519bae52744a347a786ea0dac3d347bf86ea0dac74d87a7a92e20ca142c35b0c3a0fdc12880ab00fe0a1474d94c9009207f2142d145294a0a1402a80810a57209c93486f7124a4cb46a842859b860a1425ac05908450d6e055800107e2527c024804700f61874128885106b637e46f88e07261212947078693297a1c346dc8055292a085ca63435b800202ac30e825106b620a48aa9181262601ec1f8949f009218743ea435b8cc601ec0a7808101ae01548bc8dd6850b16542c585850b2252e2128c001015612d43df800b0096011c024825106b61c0c3d394bd101218744289309265619cc72e8e0f0c7e1eac0a08f2b1d820c1491c823f0a5622e445e888910320a140cd83cd22f914ae9848fb50a563c9a428c00b124224948aa918124d24c4c04080570faa53a46f647d58faa52ba404ce551bfe187c76d863d0cde24848c091dd027652da3d3c7030096012402383f10f4e39546ff8dcf0c3e0154040882924d24604492819b0cde0aec31f863d1dbe3b8c4048eda8f4f1c0c0058049008e1e9c45e9155105e2484040932b00aa015c31f8dbd1bca0c3c93047a78e061e9c414808100aa015ca748dbc8f4f187498991810f4e2494934808100aa37043ea8db88f4f460430e93130a0e4cac339863f0f5621446f88e1703360abc39a8e130c5e1e9a428d32b0c7e4c248c0861d26260fc47da87d51cba398c72f88098d261c74317921a86b702ac25a87bf0016012c02480471c9e3a4ca738df9245e371c02a8081105245548c087d5262509463df800b096a0004128808100b2015ca748e2084a302ac3df8049008e012c00884b500020264934892510120d6c02c825086b749a4492882922aa0fc47348e711aa237d438186930cb63ed49958e850c7e18bc744871d0c2d094630f88292302066c48b838724d2249441386f7273a4d8c9968d550dfa081c128835a901339547278e4d0c3a1c0c321866e8f7f12d400083f1015605340a7949f0f7e1224254880911860204414882722aa1bdc42891e31caa39c40c48947004e01d449548c3829a053c0298059004e) (q (ReplayFast.packedGroup 6 0x3a4c01e84d881eb062c09289a5242a47fc07a8eed1e120e9e03383a680e700046bf80730503020c0024073807e01ca0ccc64f00ce1bdc91481b8815702ac2ca858b0b0a16447408edb1e123bd49a9918c815752941ba836b04da1162053c0011afd026e01e8625033101ce0a5814f017a00a635a80be800700046bf836b06c6052c0fb94ec80030dd40a6836306d60dc42c8814f000200a475680030872026c055818b0cae117c05382810e261e9c1f7926727fe4a5c013948f0a4a01cc39482710f8211640eb81e104960b641f18dcb23fe4d22140c0290006026c00080ab0cae10e4756862706c60dac0eb8d5903c20f8c14081c108d6487c944446b887222fc3df428188720014a62828088bf10e431386930e1621446ac800505031afc45f84a50f4d02ae00080030872189c03f845f0e16194442882810d1e02ac002445f8052000c04d846b1d5a029c123845e88d739d421f84431ce2539473c445f8052000c04d80a706ea0dac13694cd08b3036c5c3921523fe10a625b8eec814f3bd421f84431db65394784409b800610e4756802900020dd41b583f10caa527c04d800500a601e403a826b08b2029c21794a50b162e1c07a897d13020dac1b8854b100a0c6c5ca8b7f096a21ac21485950b1616142c88da9231a38f4015846a88532e1c0a586490d9e296207ace791b8612c474040a78002000c313865508721c4c347836306d61f2c1f1814b18bd026e04d8075245d026e1f88029293e00041ba836b04d61164001843900024dbc1f88029293e3ab4a52836b06ea09ac0018439117e0dc404d8d6d1862495c18d8f150892373c7168ee309620bd463e409b80525322001cead005200041ba814d06d6053c04d80a700060fc4a4f845f26b609ac41994a51456009c029807929920dac1ba826b294a28a451680811052209c37b80f508523a3207ac5950b1616142c88da91d0246349c98e3c80070004014809b014e0a1438980031d5a189c76794c9000a006c00c8053010220a441391550dee03d40398e7524f63bd434986510dde1bcc23a823f0d7e14ac0dc40f58b16000c2c285950b220004014809b050a3b3ca648d9f1d5a029c0028053010220a48c093af1cb2209c37b80f51dea10a49bf409b8006026c780412586ea0dac8f4409b8136135c91783f10052527c092805900aa370a092c36b07e200a4a4f837504d63ab40a7814d09ae009c0c494c5013600049608655254e049226bc09b00024b041f88029293e3ab41ba814b06d6053c029807900ea09ac22c94a5024a08ec0f680c50912135c01880811052209c8aa86f723e217c40dc8e8c89af38b409f8eb088b319548ef412588b2049476992d70062527222cc14b029e397476d802f292a020410b8829018a45549b641258296053c3808125042e0314244845924f621b443888e124d2135c04084b10062373a22cce4d1ce200bca5f936a824b221472694951ce1026e0018ead00520004313837506d6001400d8125013617cca4f807526b21164135921f25da52944308b872412360a2f9c0291d5a000c00281250136014c00c801b0002189c6cf802b0102209c37b85f300e639d493d8ef50d261c2c32886de8be70dd41b58dd301ea3bd490a8271238d11660148ead00060014092809b00a6006c000862706ea0daca4f807900ea4d64135915f010220a40f684591fd2363222cc37106d60c4422c8e711c42370c1f384910112267443b8bb288b317cc09f8e2d08b236f22f9ceb11b9611662489320824b014c00d8eed293e01e403a8e35024a04fc75c409ba3da1224002801900363ab401480010c4e0dd41b5845901361954a4f807504d62e0ca5286930e161bc430b87d52565026e002805300063ab40008d9f10a200ac040882710561bdc470809a88b347b4001800108b23c0204dc0531dea1c0493d84d71cea01cc90a40038002026c015802d0006457c94b8d86800700a404d802f006217cc0018e548dbf1bbc23a86be8be700a40a5814f1015029e01780310296053c142915f1caa129436f409b8052029ca64809b014e016c20e8ead005200042f981d71012020441391ef26c223948ff921525d63c22472c05b010220a48aa814b029e482c4728647042e031424484a926d63b6a404c073245d17ce1ba836b04da036c2f9841d241647fc90a88091cf1026e05380010c4e1a4c3858651126a1afc3608489094a12a410b823b127a12a425286510e161a4c379823f128e070404d49478952016c0409495104e39c437b93aa927b016c8368e55010220a441391550dee47c42f8920b095e1bcc6e0823f04d24eac7264935814e00a449a409b80b602044149181083a0664a4a85f11da6026c90549358296053c05f86bd017924ae00d922688eb1a4c1b185851a9d029e0028001014e03d403986510d261c2c02d8081104e1bdc379823f27563a3207ac6510d261c2c1ba836b01ea47a2235c08910ed03d6328870b0d2624f400240a788d6016c04088270dee00147568001014e24ac03b84750be2191c6d48e3d275204fc07a44758b2a162c2c28591241624d48c684af08ea3c2249ac4ad096e11d46eb40a780b6020441386f7000a01cc0538935095a49ec23a8e78926b016c040882723de001403985f3084a01c437b8e81274638f22f9c6470c9e3a02235c05b0102209c37b80051d5a) (ReplayFast.packedGroup 6 0x4ec8105169a1e63c6275cc3910b5a3ae2014c0290479457e3af82daa29719ec30b50118ca62012173c2e72021373e2dc8dcea02b16b44a380fb2029443e32987a0a20f0e4488690f1909e4f2a82bc5050b2d414e2e783bd126a04a492c5015a7d2445a163c2c706f540461d982ed049a49fa7f4c95d1042251a0d4c39b0352041c16c4fc185421e241894fbd87820f8a795c20b04d644e406486cb1e564c727dac36706d20b64964911c9f5b080c0fd806d24713e9e03690149f2b010416f4f33879a05ea795d0ef287522061e488809e4f02d411e4f1f823e0bea6f8c5b91be13c763b5811906353c662ea91d49ddb0a8443e88a10fba3bb2788c3ab064a0f4a431c8630e793c361b782e09e0f0e143f34efd8f36201277ac74f1aa91fce3b987f29ddb0a8445083c50fbe372a771c76b0d961fe2440c6ed0dd6220276fc789026e1fb2751d45b070221e47514edb8c660b8276bd119022d3b4e0d282d89d9f17449e94acb80c62b2a763cddf12d93b0692c8a289a4728a4691816a9c9f063c7274ea987623aa275ed43b22da4c7275cc7e9225e164275ac36705b13ac699b88a09d5b1f7c107837a90fb0e6c0d5875305b5095e879887d04ae226a754c95312be21846ef4e2d817638b2751c8a907a93a7e0d5875305bd3a6e3958d929d2f1c6435a84e69d271a2414a819f03f53a3614e889a9d0316b41c88e8102a93a2639893ba9d0b07ec03682029d0344bc8814e7da8b639e643d884a82c3058405d91b49ca31d7c16e4e3d8202041c0134687878e0a843438e5124aa1e2471e91d90dc21b9418983151256486c01281309ceb174c8ea4e71a1ea059a734d11f07a9398e87a83d49cbf0ebc19892ad0f7d39763958e5b873a490272cc6bf008e4bc272bc36f06c20b6a678c12119e1395615287289ca30a943a185869c9f0a8c0134e3d8ea61f32440c39b221e449c152861685e3474c1dc888084af095c17881669c5b16f40b14de38f32378a70bc39d02960a8470b4e258906121410a4e1787921f6c3cc87931c27449c82b837a9c1f1a1c38c4e0b854a0dea703d2ad23a9380e87a83ce8097012c20d4dff803a04d26fcc7230c2d0b0e161837a9be3042c0b14de58dda185a6f1c7930c2d377e45883d29bb70ebc0b64dd78252173c0b54dd392be22c44054dcf8736042c05d81629b97185c3c181cd0625371e0d386168f071e0c3c686168dc71b8c373861691bb10ec46e4dc38fa646ca056c4410159122e2bb848a9b830e34a4642bd870e0af26dec441257136e631293029b6319049aa4dad888e40426d4c43d233d28d63aa8a3490ef18d443b4da78776500a428c28b10a1188e2e1911481eb186c07a40df8c46037a6d1c4bf242920b61c5882c9b3f130ca3e4d9b8b9e524a6ccc5d521e1365e1c493d09b270e6c9ef4d8d807a4a423ebc05f252913de1f684f68d231f5c3484209830a0822649c2871925361e1c68c5e945317545144935876e24d22c8c3910b21360e01e936a9aeb019c9d54d6d8b4a50226adc03b1f69119e2a784669ab3013c7d34d5787e2495a48ec065123914ae319852a897b0b2425e44758c6a11d26aac5bf28cd354e2398f9480f701ec8d44d5180a2493a201c3c3237e100c4004d4fa80e46c41ec4c9387921bb40e1913898eb167426885e498bf16aca484c318b560f4c88f9490957b16841c485e322a6520a52cd189117e08f251bc1c500d207f251ac2a10216356a519c5d512a6257c87990ed116205b4a1d824b232d28a61de87f493030e442d6884721f205549ed9102928f169407d839102a924f60df9248926b17349e248e58f061e34a4748c38bb20f1c4004877882616f4a3848618baa43cc876816b05de1fd2428c1c30dce44e2419c5c30b42178a405c33107ad1f568de816a8f7f173c090816a8e27178c8d887f48dbf0f1463a45f3870a4f322c8c5ad02ad147e027851f27fd16161e486e90ffd14b63c292ba8a57012411d81ae894f126c253859689b318bca7744d78792036a25ec0e5271d12d602c932c88eb013c296446b80d6464222cc54b0f450a0e34982818cb61bba092c62f254903d631f87ad0ce1037e15d819a815b019c95c40aba51645c2053c2eb037501ce25086be8007189422c4001814e000403784650155000605380730156533407a800100e60dd41b1836b06e201b4034826b0006049473a8eed1ba64c34122870310da282c44480ad050618c493791fd117e085c06f8527035e07ac16e412580d237a40398001299a000c1b5806d06ea01a4135806b00a6282c1f4843d08823b4c73c8e350c6247f445f8183261a149c6d1886b268a381a001c0691d2e3a6c6e384411f810006a6680031de200046ba8e9f00e60dd41b58f07015601b40348125250e09ac5198a3681574b440024073800605340a7843900e6029c238847701ea02ac74f8ef11e0e04941408e7d0316009c8a28ddb095e26a2140c1251f7a532a092c06d00d239f47de8dda81eb002c01f8004815702ac0a5814f10160a02055c28108720dd40a5858b06d616440a780bd017e085c24486a9024a03d4036806900d602ac13594bb0aa60c6430f84591d9e3b4c7388fbd1b9d03d60a5814f017e122405e8217029a4b1407a802708ea187422c846b20d911d6769846b8e06271207ad14501e9117e03388c288b300f425e41259c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c14f94b5112d5256a4a8f1eaa33048494e87bea2931cd48a455179b4e44aca1a424da1e6225444d8167049a0bdaa89d12b0fd154469b58904aa1f0a7ca5a550d829654329d5c3972755529e0e3820099e3047c678546fa8de529aa86c5bf1dad52e61da94b8aa1718dc3b0550986720cfc15640d5a93e035430b55078c6606ba9c1c39729253c9e00e82a7270506860d08f26aa0b04f480454ff861653faa81c00d0016035a6fccead297524ae88c8df90b2d0356495802101a9540640682aca9ff03a49e4c72505594e8614f936f876a4dba9ced3c90f6d38b61d08e2ca70b047c9d0516580ee4592158c3c52709086e1c3821b056e0ac49ce54fba1e61efaa7cc78f026153d61cc9413877e504aa76c399281153ae12a9070857f0dfc15f54e9809a08f2a73c2370535538e2958202a9930e143f447818f025322a6fc4ff0b2d53763c0878b0d45532e9a292d0a9931e2ca4754c78a9e1ea2a62c24105ed47ee32f91faa983010c8f554bf81fa445aa5ecf190ee652e642a94b791323c7aa5ac207070e2042a59c7330fc93c7e14f83211e3d52c623b92e2a95f04840a1484390860afa914c3bd24524f8a938c321057d3b06006927085670f140df83bd0baa24f47608312843f21e440882b3043d529e3908de4a913074c11e42f9853e0eac9b9948905f102e60d080b895930e8c5645253803e006492954a587460dea8a5c6832295528e11e86930c661afa8a4c38922924de2a4fc01f00320352a4ec093090d036600e801701b152662418596a92f0c8417d5495a7de225a05cc0b90479524e1e193c4a9231c9c28082aca7030a241e09380a6070ef4981548d85520c4a795c287037e0f147955485850e06fc1e29138a5db0ec497654818a061ca2952d2a503f151f67bc9009027640faa38c7dd05560deaa37c613004a0ab2a33c01d001e02faa31c01d017d11f623e85969d7b43cc8768ebca27b1ce42d280fd2279516e1ca93caa7bf0dfc9ef5451a6f244bc6b654278656476c6cb54158312062c0fd541386760f8aa04c5b729b9452607f9148a8070e5414993ba9123048c44853f1854e0c529f7c8471b2d4e3e9c788a6a7bf0ec419683d29b331dcc6cc533987d24ce29edc12102894f4e87990ed263a50ec06493d2a46b07ec91a8200a7a71b2c13a4d99876e0c8c14f85d51452366491b89670192081444c93f104d54f4636787f0a7970f0414693c5868a0f8a9e1c3990fd93bf61e38efc9f8b16ec3f686a50d6e3f129ddc3bf27570ce41f14e798caa185a62fd4231cf2317a426c29f109a317a9d4c1bf22514ce603393391ae94e8e1e281bf051a0ce49d1885912d628a4a1d876b0d9651429d1c339051a0ef42ea931d02d6032408c939fa73e1b7a9d0c3b5112a43cc17b816703620324135539f86de24f294ad2951091086610c889aa46b010ca314935a6fe4dea448c3b70ef248d449a4843908622429cec8a312be1f929c9c30904d54c7e15487412461097612e931ea71f43cc98e5385a1e643b4691836f1d794e06105937112ca214c75e537f909e257c891537b8b5a365a9bcc3890b4e03fc0aa537591524dce1d583d2a6e30e442d690f90fd13af61de8ebc9baf0ed46eb536f8252173c17d93ef02d53ef61488fbca6db18a43b05149a2920afa9b5c95d1042365a3a8c7510c2d4d9e00f8011017d4d8e1d893e6a6c30e0410f4de58dd637929afc61f03354d6e08f9020a6b348bc03a806908f54d56005810ea6a70b7402682daa69343bc78c5345802a002c060533f8042004c05e4861876e218442253378baa0ef40b5532d877a218298ec3bd26394c8621c8d82a60f49848f5530387a643d478c52f9842202c499e52f38d96032413752f18c1a18143d241ad8c5e1b02083c107035a0b7a8efc67723bd4bb676387f68e0b24cc382480984e22024136525381ae5212112c7e524a6089296bc6330d814b560e1826ea5930a843a987431b954a863ef92a085e743b48c787d3076a43cc876931d05e6032444d820504e14b161e0839307c50bce1db85d514520bcc0b54e0b8fba382a960c39f28354aee38e91350ebd4ae63ba93c29da70e740838ed2a5670e041ea52a78eb6396a952c68d010d4a7642a929590820512949c72b01e2445a948c9530fd1348e2ea83bd21e643b4691528d878e509a943c2d90c6e0b7293fc20723d949668798d9a9b8f042c72d82df054a371a87ec5d121f9495e1c793cc8ff325ac3fc524f87f24926287857d092549060fd820300da459a712ce2506f548e614c884aa45325ac42c87be844739e411152278c6644fa90fc3b107a948663c48314a42f44241ea5215a212440a905c5a701f6145a904c845109243b447594130fed441e07d9106a3db1b4c178487b8cc21e82425c3c307c50886425887b04413a1605782371d0a009a8f4c8e90a2540463289010a3bf19843e651dba23e0f4a8e8c775239f13c43eac5cf0fa946d62d391b4a38f016496751bd8b4e0e0c8dac0fb02a93ed61cd8293067e0f8c0cf833f05260e6c7da47f387661fca162c7d9073616fc6aa82d3058a4c1c0b151b381f6445a8d4c3c105120f8a8cfc6090c1e1bba760c76b02323b028c7c6cb287544361c8910ca30b13fc3c087431ca945f61de85d524b250ea7b8c43d1ee13cae1de8f2aa2f30cfc1f1516d85420c427afcf5f1fde) (q (ReplayFast.packedGroup 6 0x45fcadd95b7047e3b344b18e732b624cac32c931492c73c146ba8871118a24dc2988eeb00ce1f6c30e932b2b4e258c37d87ab20c63cf2adbd5bb0fb656e475995b7265556ee32086431ced56e63ef87db2b72196437886fb26563baaadccf3d0fb61ec433995b78df60372ad8ce771ce63a2c3d895a6a2ff010c3ef87dd03120fbc31c86170c7619648bf8e6f1d161ec4339846d0e0639ea8bfd17f00ce56c4adacec924de03d476255b19f7e11c493784171e6a128489687031e1d45fe75b8fbf2b6119261bb836d04da45fc75b8e771dee19249848fbf1da256c69378efaa2ff3cc432091ab0dfe4c2433786190c363bac3d586ff2b62019c8bf824724f621c446289370a6211c49378417192a3c3c271856eab6711b475d55b1a4de3a1a22fc24708bd4bae8f786f7261a3a0c9758e769db33bcc76c843f1aed56be30e861b1dc156b632787d71232026aad5c3411f7956a6268915cab4f187421e9250ab4b194432e81fcab47190c33855a180ca14cc213424d875e0dfc14f83cf049a229a3fcc5d50776474c36e88590ff14e4e1b79392ab3f03ec94a91b4a9a31b446e151cd875e17248e6527f81a249faa0dc38f22b922063ed8880a69717242cf95289cd30e7c2d8941a90db0c9c9b94837878620022f8c11f23aa0c8494e4035806a0874a68886d106e17c4432934a90db1f5ca68883510d924de32789368bd339a42f44ec79d8e502aacec35d06be4c0403d8310ab332f8c2668bf0ab2b0e4cab383e2ab27134c5ec5355802e4d52aafc36907c54a662cd85c32532445aa0bc11f076a43da9e8c5b302c54a8e88692a302d54e3e6cb92a30f7d46e614f88909e0f4e3c1eb4df184fe4aca4a5cf070f5e0f4a47dc9451e0d1d361c2827f27f24aca1e8c27f07a1096e6f8955f0d62168412d8b4d075e564c6f88b590e9a0e8c5a2827f11f64aca3a6cdf10b321fb42d0825b169a0ebcac9859b16aa37c43ad874d16922d6c1bf832d07a623ee45788ef0bcd096eac985a10b362d544b889751be2557c2ba85730b3215dc1cc94ed0d6e2d6c3588b5912962d7c1e186bd12161fb43528b4516921cac3a284030bb62d4c5ab825b0ffe1dac6f18b4b02520c8c47d425b92e225d43658de5168e081c13d80d10772096a4a5c5a11be2166c5aa955f0bba1ac44a584ed0aae16846f8859b16aa53b45ad955f0d622d64ac9857316ae1dc45a991b127a1252eac985a10b362d546f8955f16a656544a58b5b0e9a1af45a28b5929da2d3413f897112ea502435b908906be0d74352829b282e2d7c29685871bca1ffa4a5c5a116a656645a68df107321684aca8b592b26166c5aa897112ea557c2cc87ed0d4a1d5c4a58b4f0cd2435c328865321b246e43698b5f168e566e1e487fe929716846f8859b16aa242c5a4832f2b26428c6f883990b321fb439585a10b362d542ba857306722d2c2ab8b570eea048c47dc7b50a7223ec4a55599879a4182acbc655085d5656aaf86b11be146c68d885e6ab2716846f8955f0d622d642658b52ab230ef49f1558f81a24f5aac6c5c30bc547b606891ecab1715740ba54119ada1ce4a084fc1866e3f02343c3370d0d3a4e1a18e929d9f0eec7674a35873a28d206fc03901bd520e1c49482a9030aaca40486980ce21a2a1bc5b1286d47e603891f8a46f0edc91b52658cfa49928aec59f22b950fe03c943ea7bb0ec49ee557f870655faa38c14d28e128ce1d68a32a7d7171c9f585e2aadf1534ab7558985b64d0c16c5587871e1f9aac2c01d021d560e1c68156ab030d7418a557fa3b6055aabec635083555ee29282dcaaf30ebc3df557780ee491a8fac3af23e955d61ab8b66aae70f2c1bd5571a57a0b62ab7c079086955b600a800b017955ae3318616aad30ef46e1404b8952012a9f5d3eb1219559e1b3835d05b5559600e800f0181558e073810eaac30ec46e14df18b3e16845ae44fd873a37c2082c4fd0209557e2d0859d16a130c61c68c30aabb268c266899aaab70e0c0ab4d018b3a166c6804c9d8b3a166c64e5559870a487aaabc9030ef955562ce859b17d9554ea3b8bb2a4f318bc93c86c6aaa318a431682daaa9f54d45e3554d8c561062aa5d0f52565234e46988aea0af1674a3b47138b8e1c4a151c2a320ad54562ff9514a0af0dcc15290569c9f0e7472782dd05b6062471e55498312062c0ff55418312550292cd259121904161518104a9b317eca6c42278b92089c0b45547875e0f52aa2cb7f1bae2e2aaa1c75d05b531462cf85a10b3a3142290c59f0b3a2fd228dc5210a3555060c581f8aa7f211c6c3553d8c62104a025c631009554ee1b3835d05c154e61e3879329190426084816aa1ef1724113816a85970ebc87b42c385960b0a82cc7db05424162a9bc4350c0e1412a9acb8504f22daaa99cdd7175d54c62cf859d1a1154be87991d4aa5b181c2fd875ea2bf06240c7915ea42f0e1490b8f06a2bf1854301915eaa5717cc1c29120aa531794084816c9a5f167c2ce859b1a5d0d362e483af0699549e16e871d1ca34a1c728552587020e145bc552386522eba6ffc0151bfd1d4630986090f4909361dc824c8e831d043a855219b0e447c959551f8c2618043b24221814a08846c34c5f814a317aa8ec3b90f7d1c163828968a83350646aa551b8b6e1d5c3f642fb828a20f441f8895108e0bec1a591b4912f) (ReplayFast.packedGroup 6 0xdcc1b6831100ca080431682810fbe1f742c4858f0c92185c1f8855308c21f1434684550e5e1df4782846b087e38bc7598ee10a6624fa235cd671ac20bb42998a8888c316242c783f10aa60dcc1b6831108c21154397846b0efb35f477f843f1dc911ae3ed846b05da0bd4715472f9aca39dc21f8e7288c30fc41b9836d062210e42308e8f0b12163c1f885530fb63cf4176846b95362a243b88a9088c339bc7158eb712523b2222ac5890b1e0fc42a9837306da0c443ed8a7d158e2b643bc8ec91d160bac72242818fba1f6c0d9c6530f821e82032c1d503ce07ac032845503660a0421c91110e5e19249be852708c23adc67a8e3288c34444397852724de110423584612b661ecc70a813d1c81118632c84611d2237ec09e8e2688c356ec3be86f7123e11823bec86f0efa388c09e8df690df39bc761892324f51df6033891b1c4e49ec71f472f9e0a10f477544778a521d7a230c4610cd90a060d9845500ca10e40f581d50b12163c14095bb0aa61cbc23b8c451e0a10e421e8e2f1ce63acc80b82eb0a661ec42f7886f027a15a44818e010efa14a438d8ee0988b3bfc21e8ee48e5f16242c7855300860d941b9863926fa105c93785070a4e0b740d78e2d0e5e3b24722813d1c311cbe1b2837305ba0db4188872f1cde38ac75b8dfd05ea14cc65980f918891cbeadd872f1c4639dc6fb8e8705de14cc15c8cb28e5f1ec4176872f1c8237bc719861b05721c6c97a929a8e5f1ec480b886f12061cbc2998cf5827a3812397c2ed0fb204f467a8cb30efa1cbc70a4dbf848e32026cac6391ab1222676687d78f623cf223bc4770882111c76844779dde10f476a446b8c3656bc2368f0e88c31bfc798445583de3c92140c06500de10e495441b78fbe1f6c73541b380ca10e4a60406583de01940d981b71de506ce03281ef1d4e1bdc0f58ebf03aa39fc0f38ea1036638ec8f787db00ce193c6ba929b126e49ec3eb823f05ca365429892811e3506de03281ef1d4e1bdc0f58ebf03aa39fc0f38ea1036638ec3ee87db036e3774122805f0fae06d4915863b05ca379c79041b783de07540f381eb00ca3a8475386f71d7e39fc0d98e3b086e22220d9c7df0fb6018c99a82eb24f618ec0da84551e35019675391ef0dee07ac0f381d506da0dcc6e481b3062201949868643050238ac6df84611c8a0bb494d81b71c66091c23293991c7d11863ed91111c66019c6ba893724f608fc29892811c7d0a0632187df0fb6018c99a926d037249ec7618ec9047e258a032c1d506e60db40f581b30622079c7538dc923de010c3ee87db1c460a04add8e7700ca247421292231d1614c43d4865925d63a0c6e284ad00d239ec23b80868503010c0378465010d06ce0ea81e703d63a9c6e48281124245540d9863b0c861184add41b383aa079c0f58ea71b921bdc3ee87db036611ac98681b9259e08fc1728d951b9a37fe32f8de78aa21ea26e6d1ef0dee49ec96782e5037208fc98685930fba16242c187db0b1e37343d4865912ae46326e6c531084a255c6ea4d9585ca07ac6ca89571b99365675386f72456255c6f3446b836607540f381eb1d4e37248f7836d06e645fc73b84250a6236546ff831308d537fe3ef837706da1f6c32c93090df1365697591a11b8911ae0ea846b1bee07ac0f38ea71b920a044909155008637fca60847108ee39cc73d803b1f7230cc6ca8489047603024a7c54d1ea511861b9836d03aa07ac888831307e21f7c3ee81890c92185c73986371d0e356c6fb854d08d506ce0d99111036607540f381eb1d4e372437b87df0fb61184033894f20b64ccc12389631ded4cce0db82e512ad416e1bb87dd06da1f6c11f826d036e196417294c688c307540d981e706ee0db4230826d0cb239dc0308dc500d61f7c3ee87db0312035c37780210c661b8a230ce7700c2036c6e241b383aa079c0f58ea71b921bdc0d98461129e39dc0308dc4929f4c340338dd488c30dcc1b6846092473adc0338e6e836706cc444c37306da07540f584618626253a0d9d33303aa079c0f58ea71b920a0449188890dee010c1bb836d04d606cc230930d1bce0bb46e644619cde416c73d846123d5416e381905a836706ccad8533386e60db40ea81eb0626079c7538dc90dee1f7c1bb87db266609ac5bf95b1261a091c7358de0ab631f7c3ed8dc5049639ac741533387e20dcc1b681d503d60c4c0f387df06ee1f740c4895704da196c31986169cd7196c37c4dc98dee39ac74890171c4e372475582ed25363a648bfc4652665372637b8e91202e389c37b87db2222153c74c8d75253608fc17292811d4a0e9c8fc8dc89d4f07ac0f381d503de1f6445a891f22fe3a847358e910c863efc75386372b623aac93787bd1d2a455c30e8507262614a401d8dfaab63190c7df8ea70f6219c430e926f1d294c5637e8e990cb63a92984d1a104d545fe0f781d503ce07ac48f82811e49258e32c86f88c931f7c3ee818907de18e430b4455847e1be2140c0430fbe164c3ee83790b12160c0c4864907e20a0431c91fb0c2e18ec32d95b51f7e11543d8926f1e69115633991ab0e06115478542818fbe1f6c4b18e6f1d66190c984932b1d861bec140496387e21f7c2c987dd06f216242c181890c6647ec30b863b0cb6258c76e8ee50f6246aa4b1c61d261219c43d88f2c8c93010c3ef87db0c92))) (q (ReplayFast.packedGroup 6 0x7a46448ecd049e1f7c3ee86490c2e3c141b683731dd610fc30c831308aa18ec3468a7d05da3a3a31dc37306da0c4c3ed8e8f05da2a6c54887710aa111561bb836d0fb63aac745863b10de1a2c22a826d1e5a091c22f8a4b0d9e2902437cacf065229f231dce8b1d560ddc1b686890d1a11541368f2d048e28ba30cc7c10fba1f6c21b4551a58624da21bc54f0f3d10963ef87dd07e239e2200cc8910de019433382011d9a093c200843700b6111421280312956569a212c44500b639cc6598ee5084a2a243394425888a016c32087db123e1bdc8f781b9259e109411f82e50a624a0476e83a70272374221bc40110de019433382011d9a093c0c484371ce63b4402c8551196611342188ed48aa33b443ee87db1dca336c2a8865f260218643d4843905ca06ea21bc4011d9a093c30e844b0c76248c6299155124219c4ad195bb086e3a2a629c24f1d9a100431d89230896314c66f8cd91d0e356c6fb4cd9889618743ee87db00b206ec17281411bfe3812629c61d0062112c8f884892562141c12787df0fb201340718113034e067c3634923889618741b683730ed618fc18986711242247c8aa86f7256e39dc74380791ab637dc2a691908c77112c30e87dd0fb218dc31d863f0ce2248448f91550dee4ac495b85070ece0b5c491463b8c6e112c30e87df0b261f741bc85890b061f640c48c5307e2185c8fd863b0ce224848aa92b119be141c16b876698a7112c30e87dd0fb239dc77f95a312424554958850718a510064378ecd049e1f743ec87db03121eac3d887b31e7218dc3af950b0a0e0b5c66c840119b6112c95888b50dee337c2a787a30f3e0b9431d865f238e39da66fc1411c31336e3ef859306f216242c18ee51da20fc48fd4cd98c3a3baa200c24f10de1eac76687b31e721f743ec950b05ae248c222805b0f6219043d581190f9e1f6c4448eeb1c3a153c20087a290df21bc7474923828237da437cc8910de192431c8ecd049e1f743ec8cd90cb2153c491852518a71ef43af49238c9218ec6298923088a0e9c66d8fbf123e47e40a08dba99b7050470a4c53888a192431d863900a2038c293841b26fa11a46298f0b1e1e0e9c30d87b31bb201c44344c53888a336c48f8fbf1e52314c2548dae99b71bdc8f7929b244a4c9417284ad026a01c46f04cd990de3224032866704023b3479e844500b632ce544912c991301946c0486f849e3c1403c886e9907149477d492382823842437c54d08ae45ca3bec7d90f561eb476285252a5911563ed919e849f01943ee836d0fb60dcc188845503d2093c6b38e6f1d7e38ac321877d1d9221bc4918eb31912320c1298eb699132a249954c838c860164797891e9247192432c8ec30b1206241f785830fbe164c1bc863923f63adc02881e91d7e320c76282351245320e30d80ad18f7539475d49239aa20d943ec83731f261ef4292952690df112c2228eb31d6e197c324477d80ca093c6b38e6f1c5611540f48ebf06ca0dcc93686f7123e1df44378439089611147598eb71b2a3544abd937c90df03d47628f93027637f23bec23508a9093e22a81e9049e320c63d8455049e21bc3d88c830df6248c339843908963bac9be813f0ef9248e48f86f7256e248a437c7df0fb221ba641c1e900ca35dc6b28d61151249b437b891f00c61ec43218065225a19b421c861d0c3635ac6bd852526f92a263ef87d90df621be11a92d6849f11540f4837306da0c4403287dd0fb6093c4378d7d04a7197c129486f92462a2432f886e951301641f887df0fba1f6c0c486490c2e186431b8a8918f6094c7228f350f66029a63dc13f1c752a263ee87db1512094c7904a898fba1f6c2258ee504a7152c3d4424f88aa07a41b9836d06220194127864915123b641298c45888a112c768425380ca094c6b74a899e9e1f743ed8a89188a35dc6b28d7d1ad60bac3d0861d0f5606ea622c13f15131f743ed8e3b1c8a38cc71795bb0f521e8429887ab084a49f4ad3424f80ca093c6b28923827e388a127c065049e19646be886f827e3912127c0651e9e11540f4837306da0c44332824f05d6392a3bec1410a4e37ba127c63b03d201949678871118a093c298877d1c6604fc6b7477d80ca109421c8253088a38ec76c813d26fa149c7064253887201946bb8d61087a04f46b58d5d0a4e4df2127c5fb0fbe1f64782824f050e0a3c360424f8fb61e8c3d5863b259e1bdc48f81e904ee0194725824f0df6094c09f8d772b4e11046b58d730e5f0144a72425380ca19cc09f8d76849f1f6c127843925de094c6418c890d9e3cc2129c7db0e5e33e436982528e5f1b74129424f8efa093c129c13f1af1093e3ed8255049e094c437872f19bd21be36890fd19dd1df663d872f9e4a11146c0445586e60db418880650b12163c100828108aa18ec33e867b0cfe194432a85531e7a3d3c1bb836d04da0dcc188872f12061df4235886f19b2388a437c7db05da24a466f8cdb10de1b4471f490386ee0db413687db1d3239dc77b82ed048e21ba3bec37706da09b43ed877d1c463a0c177853310de33dc3688cf28efb1f6c91582ed10e223143be8e3f10de091c713486f990a32043b88c888efb0bb43ed85332b4233dc679813d0d9e4a5c708472f86ee0db4136837306223a447378e2b1d6e3b0c17a85331b7d11ae78284619dd610fc6c044558312) (q (ReplayFast.packedGroup 6 0x12bc46e4455895e37aa200c061095e4cba16bc4f1264e445a168c7dd0fb6198418287a084a73c943d68f3884830904221843f1da909066b9843b1ad507a66228d6f087a35aa09cc183267102363ee87db04a500ae0158f050312023431980738fbe1f741f8956a80cb0fc4782402b80ca00ac6c040518a4e55ea015c02b011a075c792402b811a07443ef87dd088a07a41f786390c92486c330805100561f5c3ef87d90ce61bec09c8241235601cc78542418fbe1f640398e9c82731c0c37e8ea48057014404681e90c9219840e481c703861f7c3ee863907de486c2228641123e47bca788531124a49a401584450c82016c48f91ef244653c429884ad095e04fc6f081391c7d00ae02d8081005600b41688119026a090407193971c110b461688db3123a363a168c2d1123a4e5c78942d1a72e38da120cd8b2322363a028c08d03d2192433087df0fba18e41f7921b00a21114320805b03a607447488ec31d921bfc3be8673123e47bc91184ad18f507a604681d31d9a0904222864100b602343e782d100620b5c0a0813f1c8211543d587b11e6a153c0f442d7811a100416b8031088a190402d87cf028204fc6f784671c321ec422ad5a71b52248448f915523de117461994f10b4613c4289847f0b964c9a200c6370fba1f64a8587670f56141cad3914708b90b461208ee1028204fc7008e2f0a5245d2120c4450c8202340e982411d663efc48f91ef29e214c47598141027e3804abb8e2e848302340e9844500b600c4a55824083d31f743ed81e8848319047df8ecc83d319843cf408d811a3a3a0f2c7dd0fb61f0c0f2408d80ca02346c041e58cbe152c3cf408d880207a4046886b22aa09041688401011a1bdc48f8455088a0904438926900b22ae432187df0fb256bc33786fb03ca03d42408dae83cb100404686f7123e115422286430cde1bec92887ab00b207a40f28eaf084621c49348ab9118a24dc29887db08d612d43d18659066a18ea25ac7df0fb236cc240c23b25ad11ae3ef87db0dde0a14796424183d2079475781e90802023443892690dee247c22a84450482231449b853100b22ae4200846b09021eac324841d080207a40f687db066a067c33e87a30c361eb43328db129ee3c4a240c72f090236c430d852b1b5d12062958da488d7100492886730c361c0c3978f0e85a31f743ec82d10c6e1d9c2838eeb08bb187422592b088ab023437b891f10e249a4200864303d207940c4824108aa0fbc31c864908d61cbc22e446b80b2186c2358efb089a2ae422b88bf1b5d117622e844d0cde1c0c98a445d8fbe164c1bc85890b063a747778f0f23f6196c7898f0b0f5a1bfc336445583d2090404686f7123e21c4934840103ca56bc22a845d089a112c76a445d8c8619bc2408e950e063b5222ac1e90482023437b891f10e249a4435915500b2100432187df0fb2115421c845d1da22ae40188c331b421224319823b0d8d1156ad78eeb08964ac433885070f5617bc2b8408d80b210040f481e5011a10e4226844b088a115474a872f1d391156986927b096a1cbc76884551db912d67858eef27323762235c61b1e1e311c77d42418fba1f6416887c92a15023620081e908d6023477580310aa102360f481e5080211ac75782410d1a01640f481e5080211ac757892524d22ae448f927b261a12d411f8edd1ba23674046869124da38bc03881b720ca3b42348cedd0fbe1f6c4b18ee48d1b07a40f2840108d63abc120892524d2120601894f2848356bc02c927b0c864b3c17284b5047e19bc33886fb0f561a3407a869100620f9c25a827d0482016493d8643259e060ca79882924d24554619848125611a463ee87db1dca258476e468d8fb6037479444818fb21f6c39a87310e5a17e4240869112ca1fcc687833f19a1154630e87dd0fb20b4431b87672a16141c3d59313228e568a235c1e903ca3abc02c84010c8607a493d872f08d63c2c381855105a20b3c7948e110c3600b430cc66f260a53ca2a8c05924f618e41f78643259e0b943ef859306f216242c187db0312154479691fb1dee186455c863b8a5636aa30cc82724d247bc49289370ce614c43d587a28aa3016493d87dd0fb214ac6d58ab924d2249407a86731e521eaca85446b8e5e100432484b5047e190c02c92cf03d21f743ec865908d6154455c86190c7603d433e852b1b4a36bc38191832a1519f631c87df0fb20b440cf8daf09521b1a31dc40103d2190c02c92cf261a1cbc324865908d612d411f85510c3249b455c82e50fb6247c8f789370a621dd43bc863b0686067c19f8c7904f2343231dc63b027214ac6c2463b8a56363a30cc059157236cc040802d1c320b3c29545518c861f743ec87db104e49a48f78925126e037437d86730cde1eac3ba861b0aa23cd2235c6490cb2196c98687dd0fb2375477f8eef24da1c0c719846b24d2249407a86731df61eac2a8c2d12a1511ae0388059157202046d0802d011a4eb470244558fbe0ddc1b687db0cb64e6413586f8880307a40f68f24850b1f743ed879f0f4214c41728550849f20349d241e988023c946448ecd00ca0d941b6837303d2093c33e86530cfe1944189828507c6334c66e832519f910963b88f3c850b0dcc1b68313031218b4212846b26fa0a1473b8eff120614c449f8c82850b110c02882851e2d093e0c4862d084a) (ReplayFast.packedGroup 6 0x184c01083f502960e5c35a8cdf055a1d441bd858504290fd630086130ec20094009810d07ea15aa66fc3c305324eaa1fac3ef07ea16d42974cdb99b626544c3898d19bb0a6457a4cdb963a1ac44e88b378b3e505a599c34107c5299e2d085dd14cd2c7658e89a295eb0ccc57a4b1d898626a2546c0f90289299ea0b89bc93d716842ce89ea90cf0f0414683e3067e219c5468b3314ce0ed419194bd163a176c59b4867aa3e219c2698987139626344cd83230aae26da433c5c110ce2632623c90d0bcd0b16162898290cf51cc8ea42c5858a1af44bd8abb138a09ec93f89a8858b2aec2df83a502961f643078601004a184c361829310ce058c118823b058a311ca0982ad06f60f6c00d860922ce004c9529240988f1824300801b188e0f8c1df9167248207e466cc4790d1d311e012861307b654241bd42c5874a16fc0b1823b029624b41ed82c4925b3ad41f148679576183c30086c3052635541d2815b0c0200943098529125a219c6234abb8532355435983a50b7e2aec0b18f930c1233647de83e3077e336c345924099b70094009852925b63bd40894cd99aaa0e942df8abb02c61804309892c99a3131423f93b099674de49f485128293052442088ab07a52caeabc812125392c8619583d285e3081c06882f0892b131424a4b118dd209c2567d10929352b1e4a687b89577004c0108a7d8d621acc0604a77874a058a536c3331f85298e1c28e5e93d30e4c4f44a5f8b764b0252ac2a1078e4862506d4c303fd0c8e14f83230eea4dba4fbc7d9029616fc88c49f3a23e05524f4c2a106660b7248ec3851e211b661df8310860727a455d80a5141906f606481688303009400983ef030244640a583631dce1fb4181810f037a386a181c14b06064ca21f2c14b004a006c0988e4707ca1df40908b2487cb04844fb430395ca158459541bd8a1a0676588877d13e506061f78eeb00560d943ec87db06e6182401280130c260604283850d1c3a044c16d819d06861e7c79e81bd0e622d0c3b88b24837b1f6c30986090f3e3cf41f88f05004a006c59085330262392a0cec1810a0e009400983ef1dd6143470e811319a214c41b2802b06e60604283802500260fbc775850d1c3a044c16d8cb30c420fc478281bd08720c0c79e864b033a230449b94f11d1e077c6c0419d87de3bac0158e67007a1f64307860122aa46046c1819d0912085c36343038fb6182430983350f4106f63ec8cd915a61cc4567418187de3bac3108181196606f421c8cd8837b0fbc775802b1cce00f4181418194be0fbc775802b1cce00f4310836506e60fd42978181055e0b6c08581bd08720c0e96f8638837b1f6459583f11e0a0fbc775843d08c207dc7924181830206f42ab8cd914a906f63ed8a7714da1824309879f084a298a0c0c02b1cce06041f78eeb0c420fc478287db0c1e18241f280250036184c15b8ecd14fa10e42ab86390f3e22d48c38f3d0dee47bc325871b123a17e4725813506060b947478067037a489411f86d90df23cc253ec7d919b22b4c3998ace94bf00ac73387db14be15942ac8cd119b22b645638a55056e3b348dc833d14f933661f88f0507de006c009808708c13346015836506e6334252fc02b06ca0dcc6598a5f19a30d0c16d4cb38056399c0128013055e0aec0898e1c99130fcc1fa8f371e72165a641c9a923a6260a63dc3c71f8131e60688fe098a7006c00992330009311eaaf823c988b13144d14aef829616cc3e34a2195de0d5c5104c338efa2742595cad30efa27a258cc3c124092c1600d802101ad2bee283840495eb0e4c4254af18c02004c5209493072606ba574d567233528768da838d0d6a28723bec77d22c22b9657283f107e60fd448185eb0bda10ec7808f050b2d2b961f785eb0bda3bac773911895bf10fc7bc4ab988963dc254dc43b1ee92a46224844321652a261cd819f1e1a44723f9c7f32219292e150839b280929061ca8293292528be00d8013010d25860c28187102124fe1c995aa904f09f48cb477d904e26f43be89038bde17ac2f68f151e2e446246ecfe927c1209e3be8a2f0bcd1f5e46884928efb266c3be85ad07221f5c413855f0ace159458c88dd1609209e41389af0fae15844de48278fae209c1c885ad220e2c8446ec4f1236a03ec42fc84911d61442413c55b0aae2cac8838b048faf16b43eb8489098621bc48788dd0abe155c42f910715e11f5e2d69371121e24fc46e855f12c11df64cd8827097e1f5c481877d0b5a24fc517d371121d24fe2f188dd0b8a155c5784903897e15844818ade8efb2c1457285b50ef91f5e413899b0b5a1f5c487893f12c2157c46e89bc92c324fc2d691071656178c2e28afa91bb23742f1493f897e159c481910715d1248e1d883d2920716bc3be48dd8b8a170c57a486f872243e4a1a485f95d2130c57d482789223ae23f9d12f27c11f5e42390f9221a143488147cf8e5603c474047c78fb6176488c477d87e60fbc255872f81323ae2396c7c70ec11a36226861d006247c4908868c8d2317ec30286c28d1b015422680808cfb016c017885e8ce7187c3374475809611d40b14649871e167c3f4463b8922222a31cc03d262518de2d893c28c330e4489093e08aa312bc2568de0896b3cc42568f04836f09840db44818c861c0c30c446b89623752233c7df0fb21c2c35f406180c2)))) (q (q (ReplayFast.packedGroup 6 0x35842de839729c235424bac30307ea1df400d92d08efb0fcc1f78d7309551c561c691b48aa31fa49f0838f13b90fd62a8899b04be26f41fa83030d62004c1f983ef004202f425585b513ae27444ba89a9135e171c9f084c722a247022a8c30300ca1d442e086b104be26f41f2c97b0efa2742181c25f137a2654aae83e5132a097c307860100261b1c3618689060615440d7890b0ae10c0e12f860f0c021b0c36383e50e2a1a244ca8abb06060004032802500260fcc0fb833f19ee15bc08685b70a9251f22a8c60f0c021b0c30486c707320f9438a93bb132a006c2a89167145e07e2181c013004203141818f9e87cb183c30083e50d8526563078601132a1b0a507c3c122990f9614c83e4932b0a6434583e48aa3183c3008fbd07321b1a1f2c1e90e31019658280651bd616241f284bf0b061f643ed825f137a154457f8afd141e171c2cf85df121e43e4ac3872b030115460f484b71e610f963ec87db04be26f40f483f107ca3c2c7778b051bb212dc57f8afd141e171ca0d43e5803600844ca80d703d215441f249958fb21f6c12f89bd15fe2bf450787a78b8e1df62cf838f08d7206c3f4425f8bda17ac12f4429888211347b4425f8bde097c3ec801b2232451421489a884bf17bc0f48171003600842f580d704be44643be83e50aa23c2c25b8dd887cb07a41f88ef708d63bba12fc25f0ab60f92214c1e907e2368c8ff84291e11097e517899b07e20fbc3d38d71299e35a2120c0d1130507a64ca89bd144205c40f48ad3132a26f451085b302962acc88c82410fc218041f8861307de06047758f051e2e10ec5928a9e83d32b4c4ca89bd144216cc0a58ab32232097c27281e9153d2b4e5698ab304821f844ca89bd144216cc57786010c262b9456c8181164b15842b3875e95a709045598995137a28842d986cb03021cac8f9895321da50ea559c9950bd626f2120ca21132a26f46448995137a2acc2ae85670bd62c945698995137a28842d9814b07e2009400d801307de44640f48131010e048412041e984be0fc400d801307de1c4404381e8956726544de8a2115de31146b58ab316862cec56983b10ab62c949f1896b10b234326b5c995137a2884644c5eb13ed31164ca8ae5137906060c08c88944326544de8a210b5e097c27186b507de0fcc99f84aa944328840b98995137a097c3078601002600842f685eb017e1b1c14b801b000a44641b28377005608f2510c995137a17ac2f6825f0036004c01087d90d664464062870f000927ae27880fb0916227a4d1c5eb223126563658c451b4a36ac4f589a31b4226524f5cd8b04be0f046b58dab1e2e17749948da50b8e31141fa86cb13d62aec1cb8a671f7a17946c791e1144136ae6228b1c9b53380cabc447788ee0b6256fd0b915be431a6d2c25f07ea275a536c39314d936862ce95609b2b0edc6e14d8b84be0fd430786090df135ae386825e988b097c35a86b107ea275c4e8918f12ca43e42cf87e9071e25ea3e3d5132875097e3e389bd233e35ac12f47c784be12fc8cf8c4500260fcc1f785af0f8e12aca698000988b097c4e28c45135130ce1d78df084bf467c12f8d8b1866183c30086c31b2a36844de4d9584be41826b9c60f0c0235cc361425f84be30cc30786011b2a1b0c6d0c5ef1aed367630786010d8136560ba825fa33e0f0c61987db0c1e18243008aef072e26f412f8d950ea21b046aa86f3051a4eac4334d958c1e30cc30086c29b1f009430995089867467c3ed860f0c1200943098c3302960e846c783c30de6082c144837b2a120f8a6c7d19f1866362e577817a98a717242f04c3392ea240c8cf860f0c121bcc619817d04160f243ed860f0c02009430983950512314c1bd86bf2a1235f2619c6bd186509061208e329b0b0ef49f541e983d23b6262fc38d18bd2886486890f21da43e4a1d8a211685360e1cb83e29afb0e641f14d7b8996179a6bcc289163135de307860107e60fbc99f84ab1ae716ec36049eb93d655a26b7c38528692cce1bf832b26e526deabc90f5293526361c98b3284bf35ac67c83f5004a006c4ca83c328be04c44db825f131a51cc6eb425f87861e2419d831506be097a6b5c3f51acf271426589a89acb16841c191cc84bf183c304878924aa0ceca09831704be1bca6b0c9c509a6266a6aed59909a2564a6a8c3f107de35447bb843d1ab711147b54d5187e20fbc8558ab92185343e09090f69a1b55e459243f587ea33e61e6905099ef10e42b84b1187922c4267ad1c907a533cea9f890e93db130c2f2477d93da1df457e4cef81a23ec2578d3cf121d2bae1b0884a94cf167c2ce8aea930f03f42f843f587ea26544c389d10bba272e55d8174930f261c57882910b3e26a42e285e5121a43cc64149879352171453383e11396167c2ef890d121e43cc87c88b3130e2bd48ea898c95e3212c1cb877d12e9299e4d48a6713460a64520938312f637044ba4a6795e21384533898719b70e4c66d4af18036004c0438299068a1a24578820294cf004c1f983ef0042299c2da86b5095602f466fc39719b70a64a494a67855e1f8430080250026184c3b38113135e03f439c900687eb2c7466d89950d620f0c4e883f528be26a44db84c71336159441689ae87eb0abc3ed83f523b2176c4c6875114ce25d23a8c14b0b7a44621fac3c30d621f6c2ee860f004a) (q (ReplayFast.packedGroup 6 0x19040158e670c3e029c6c08445024a0234766830f111249440a0891f1c3a47bc07194f10a6204c2092c2e51d9a00ac73380a71b0200bc1b687db06e63a3c189831126023c1494d886b23024da479c88e50a9e066c3dd861f1e490236766802b1cce029c6c0802f06da1f6c1b9808d05ca04940dd8e8f062204b403c8f05253621ac8c093691e721eec472935f1e4906ee0e2808c824b0db41b9831300ee0c52046cecd014e36040468077036502360928f3d0376023478241bb824a3cf47478ecd0fbe1f6c32781bb10e235d499a823f1c9601c46f5825512c63cc20ddce8f0c9e049479e8ecd0056399c0538d81005e1f743ed918703763ce49b4885d0dee35d499a8e4b00e2153c6f587a904aa196479841bb8fb21f6c3de92bb25161e042838eeb08ba3c92092ce8f00a63b340158e67014e360401787df0fb648ac4358871230223149b48f39037601c403c8deb1e0a04941d393251e623c5c0ff87111ac506ee76680a71b0206ce09f8e4a824b4a2c23040a79d9a0ddc2c4836d06e6163c0dd8eaf014e01a4036806f00d637ac1358e8f1e0a392c188824505d606cc79e85530a663202053cecd06da0dcc0538629024a10dc3e081e3062510de76680a70c5204940f187dd06da1f6c1b983130622194c21b447780561f741b287d906e611da314c02b1cce1f743ec82af056e3ce43e2936c824b029c01583650fba1f641b98125132a11de314847726d926563c08f3d1d9a00ac1b283731e720b6c0f18e8f12371ebc1768cb48f031f743ed910e824b029c0158ecd06ca0dcc3e282db00261f0479e87df06e6163c0f1926529b63a3a053c0130056399c76681bb1d5e1f741b287db06e63c9448d91111e0a239409289a30f561ef44ca8db905b63c5c77587030882029c0228cc114a23a3c8ef87a90f02499a4d1cecd12362394092802b0fba0d943ec87db06e61e844d185fb2a5a26a6925852905b123960158e670fb20abc15b82b51e7238743de8f5a824b3c9448d91111e0a19040158e670c3e1f6447289a324de3bac01e843d033621948c09187124218e48f8866f0a0e122437d812493473c9448d91111e0a3b34015836506e63ce416d87b3132a330c2208f1691cb004c792891b22223c140158e671d9a06ec757836506e61eac3de89951b720b6c78b8eeb0e0611040228cc114a22394933491b9e4a3b34444891b0f9a268c9378eeb0fba1f644d78e1d0a5226a4157862f0ecd26a601589a91ccd26be0158e67056a26a66dc92731e09268e01581bb03f5246e01581bb03f6004c792888906ca0db40dd83e31d5e3b343ee92731e0a265478b891b0e06110464b8d1f19fa09e438c8c710d5e53ba4cac99523022484ad3846d1dd526560158e6723ba4b8c70e491b80263c940158ecd1d5e0d941b683e30fba0dcc78b87030882347c67e8719037e32bc26c82da836700ac3ee87db03663eb20ddc91b03ea3c940ed8e8f03763b340158e6706da0dcc9718e1d23ba217437b90171c9647ac00780451dd610f478291110a9a0c4c09a491b83ea3c940ed8e8f03763b340158e6706ca0dcc00b800b00de01ac7828e4b087a246c775886b2516460416d91dd1c3a149c08941bb837626540fa8f24932b190c0158e670c3e3b343ee83650fb21f6c1b989951c3a0b648ee885d23021bdc49090171f7e568c7258f390f5622242a7924b133717ec3cf499583623b341b68373008247ac725831105d62ec20ddc1db1d1d029e0158e670c3e1f743ed91111e0a019c0568f310cb20a143d581bb014e0b94a638e4a93070cac4db415381f6054a4bdc001114125d61b7836105b1240e10e8d908c27004c31994ee8c03003c92f44b5802654e46f243f19d9e43bc8e941e984ee0c7415841818542348a009c1e907e225d44de8013029616cc572890303022b042f584b5223106064ba89bd0026052c2d98c890ac2159c30086130ebe268c2c481808027004c0b949758bba004c0bd44b7a09a243a1a6c37f16410b1625b90d884bf0d3462a824b27d509062ec87fc80430e0c491401b878e200a009c2c5138a004c12f89bd03d2006c0108d671352035c8e1898304821b4c1dc8fdb09d64d2c35e89d090cf0ef4a3987be804b0efc01247ff8666466a3bec5c71b4d1d461dd94d08c1f0f0c6be45519f9653ac846440787820a2489c42c5858a101c12f89bd00261ad42e48551121a43cc00981e90036008406b91c31905154658e85e4880f004c12f89bd0d6a299a162c25f1395019614c93ba8027097c0098174804b0ccc9b240138aa2097c55d860f00ca12942a88013080e00941cb85bf02c6044c77a825f15760b12307c4eb00c918261de87be880f1544a768407058915466ce840780ca12fc12f89bd1576179c48790f912f619244e843f585320d14a0e43f38b3e561a162c9f70b7e0e6412f89bd058a1fb4146860887df0a349dd430387324f120cec3c30ffd01961fa830304be26f41f983ef00ca12ac203877d0b3216f42dd85c9033a178c487884721f2154450e89fe87cb0a6438c40658c1e097c4de83030d62004c01080bd00ca1d442e083e48c1f004c01080bd0c1e180436088670c1e1804360825f058a0a34181860f0c021b040328751072e097c4de8d550c120b12433c39904be4f2c1624609a776219a1fac99b12ea0fd4181825f137a183c30486011aee) (ReplayFast.packedGroup 6 0x1e24461467380ea45ca338c6930cb606da336c59b0bc518ee34487188c73102c05b84aa8c6b442448e462989e2170c29b41098b9204242f046178f4a41643cf40918d2a024424340138026393a2c4c0132a35160e0098e3c8a5b004c3a044db8026537226cc0131f89128e00992c88943004c6f244818026371a23bc0131d0911b6009888088d7004c709446780263bb2230c0131bc5117e009940e886f004c70b4431802614b2212c01329dd108e00984d88807004c35144018026372a1d3c0130dc50db600987828603004c20142d18026522a15cc01328f50ade009948e850b004ca3c41038026040a140c01327d9094e009926483cb004c8a041d9802648b20e2c013243506ee00987568373004c48441178026045a0dbc0130c2d009e009802683670e4c49641998bb61e1c3fe41978882136c20041258c7e186c98b40f58a4e4662056c59f0b8e11aa053c5a528210236881912b145101ce00995412295015e1929302807300ac01c8e531cc20ae46f94039a4060adc15d8dfc805f023402b8f0500723c940f08e8f0c9e015c782806700e600e4792808d0056399c3ed81f703e636042308eaf005e110c31592971e2e128c70e8db7043a029c42e86f7037249ec11f8f310e220372053c02b1cce1f743ec80df032e3ce4157872c80e700e4792808d014e004c04680391e4a01cc3e587df0fba1f6c0568f310ca2189c30b8ad50a621f743ed879f084a2b32056c0130d9606c401c8f2500ae3c1404687df06ee1f741b687db03e63abc136824708be28ac64d86cf22963252053c1e11d1d01ce01c8f2500ae3c14046802b1cce07840fb8e8f1b0224dc01788c7105e53ca01cc0571e0a01cc6c080a700e6360404680390f860b44747802b1cce187c02b8f05050a196479894fd03e23aba039c08d00721f0c1688e8f00ae3c14320802b1cce187c0178445050a17ec32c8f31015a3c5c039934f29e101ce0158e670fbe1f6446088c52302249448b8673042e1bec360403980ae3c1401c8d81088a00ac7338f3d0c82187c333807324a219cc3d582530df600ac73387df0fba1f6431781ad0ebe085c28385251b1a3baa039c4450056399c02d802f295500e679e808d00e603d40ef803881eb07c4046403980ae3c14747806700d602340158e670c3e1f7c1bb83651d5e04942118f3100723bac0f28f1725a236dc11e888b275e1c34244885d0d22066201cc06b0056399c30f866724de3ce412980f510d22484071918100723872092c0571e0a10f40928eea80e73cf402b8f051c9601cc7478929014f10f42208eeb08da3c5a039c1df0119015e046805700e63c9493192971c9638740fb813b1b0101ce02b80a71e7a02340158e670cce187c31f80730366387401c9181124206dc78b844d1b0249bc12981f10cda1c0c75741b7811a015c0158e670c3e06cc70e8039230224840538f3d094218fc0158e670c3e199c3ef87d918d2094c33686fb209d06ce0db805680e700ac733861f00ae029c79e808d0366392c03980391c3a06de3188d5880e721748c086f7124249b407a8e8f1e72062c31a8072807300ac73380390fba1f640cd80df055e3ce43e483008367015c0538f3d011a00ac733956f0a9a17ec97b8d591e72387407a918b01bd015e0538f3d011a3bac0dd81b31b0206dc0e28f2500ae10c4725405783b200ac733803d00ae02020ecc63f0056399c312803d0fb220a493491552302249431c819b01ea19c428382af1e721eac36441c58caa1f2ca6b41b7836636040dd802b1cce3bac312803d036e3abc0e28f2524c6392c02b8081105245548f88489011a1f2c32a87df0fb2189c34781e108ce1b1c37d8e8f1e62085c44241c58366360478b81b71d5e06ec0158e671dd6189401e80a71e7a18fc240870326563a3c492807b24d2153404080571c9506de78b81bb038a36dc0d98d81037600ac7338eeb0c4a00f40538f3d011a07640f98e8f1e4a193414084890d1a4d346f586fd036e3cc2140c0a71e7a02340ec8e8f03e63c940dd8eeb0fbe1f6411b94d90d8e55bc3178e4b04a6249a0e2cf171dd6164c2c18099092212ac5ec41b3837606cc0e28f2483cb00ac733863b25a236da0e2c06f011a00ac73392ab25a207c47988db725c23aba0ddceeb011a00ac73381bb1e4a112c6c0806f25563cc49688db72636198c74781f11d5e1bfc123890283773bac04686550f9606cc6c0844929ae3c5a0d9c1f70119049602291ea814f0794046cecd014e360409281bb05023c9404681c51e0a4c040d941c58056399c30f802f088a49444909181038902360158e6705023c9430f81250376023476680a71b023cf431f83a724e63c142229251027e050448f8e4b1c3a47bc07188b729e10e9e140802b014e07fa140c125074e0a0479e43a780263b340158e67014e360401787df06e6163c1d387c51e724da442e86f7256e3a3c0c59264874f004c7668629024a06ec053802b0fbe1f741b2837308ee0b6c6618cb514d20bb41778e8f1c96195cab786171e0a18ac23041bb9d9a1eac0dd87811e7a1ebc23b8f3883771eac766802b0fba0d943ec87db06e63c943d988891e721e8495d85fb1351049609281bb1e0a198c0538d811d9a04fcab78e4a8377004c092818b0fbe1f740dd8f250cae189c30b41bb9d9a029c6c081bb03650716472819a8377))) (q (ReplayFast.packedGroup 6 0x1a240fe8565010d228e3588114912f1ed44a683d6909b00140b947378ae6475236bc60b0c06062c00880190312021c34781fc8aa30e749e842bd93fe268c52d417f800a2642062d541018a50520acc5bf14ed04564c8897704fe2702002c005067e55040028a9f018b004400c8479010d001606280050786274a062c0c5000a0f0408a8a67000a0efc1d4898b0fa6271c4c289770ee6225a08aca05077e0f045128a230fa60064011812f023e04544299336822b0efc1e08a2506420a7c1c383a9111a204415e83db203d031600283c1077e0f0c1d480c5022a286c59f8a6f152628245234115822a00141e083bf07860ea43e885c902b229cc50f8a9714920e2c103829f1022214c8ea4159800a0f040ac8a23077e0f045128019004604bc08f832107b640b20acc1150b92167c45187ab000a0efc1d4817f0032008c0ac87f528761c6c32286d7130a1cdc097855112de240468795568aa3062c2a8907105ea40822a8c18b048e047c80e42198d96154412582471f8d056600283bf2692262a08ac8a3007200141e083bf07860ea450b8b2f151628fc5048a64818b1cac4518d550022007c002835d0fda16ec0628599004653b408a83c1077e0f0c1d489a9043229cc54b8a4915da28045898387053e081c0ac80a501fe21146c4889a8433008c00881150432293452b89e1014a259cac14219870e1f4c10c89ef14722a0456d8207109908661c387d3031208645128a7f13c6081c0ac80a501fe21149de8f8284330e1c3e98189053e28244ef8a3126f203fc05288451f0608647c24a09853e1f4ca5a88531e3126a600283bf0786287c5038a09142227649bc8967a2d22112451c72b000a0efc1e183a9114618dc4d48a1f140e28645048a170ee64efca5b89669353228c00289c70e5618dc1e083bf07860ea41ae89a90fda16642db8a7d0b8e288452687730e2528861c38735147228845404a7d94e61cd458949a9965e2a2c51f8acd14c9228e00283c1077e0f0c4d48ad307860efc1e0838f151e228c3998a730baa4f044b290f90fd24f842cf89e102e229f2451ca8f071e29a44518b3c951f2a3c3998a4c9147290c10387d107521ccc14f88a312da3b3c57b4abb9576295a569cb3f167229bc5498a47159b0e1c2ea8a21840e48da36cc1190db1001656686030c2a00143ec8ad30ec2288479c4ad3868a00141b283e2959b00141b2917895831dcc5494a9f867e5052002c18d031e2a7c1cc800495771ccc5734005800a0dea559cab3167229bc39a8b0c95672acc52d873114d12a7e0008a9f224d2ace399873916112a7e1cb839312e227344c285ad26d64f82002c0110032007c0a580bd00092a160c6818f072a00041bd4a7d965229943998b2c9443271c4e6873313090496092920724d900a61ca8011031a062400f82970051268e07c89ee932f0c7c1eb4767a6e24dd201cc9970c0600440c680230c2a063c5108171021a158c3b38a7d07c20f7c1ee89a306f61f6c01c8a7314b629bc4f083bd0baa27fc9518119023e1b645264a7d9442299e1a28a518316004400c8189254a5052517c5ad271d28ae2728e0e8db3062c0c786d894431574510498386fe260a510ca211309258e3bc8962944326444cb89cd0716260c4d94a1d853e44f24e5c3b1139528361d789cb939635b24ffc0fb01fa27824cbc5ef0ace004400c808713fe182c2ae84350ac6180c20c80230226265c5288a1d01f628344f049978bde159c0088019010e182c2ae84350ac6180c20c80fd143a265a506c5670022006404385b10c16062c0c483a51aaa058c4fb87c91419287650e8a211ffe11247fa4a21887e110c7fb4a1d9e923d1c21d8f4a93ff158c4d549f78022007c53e49f38022007c05e86bd26cd27766aa863702e5275e766912693a30e24a1349cb92be2716458834c9347062c00880190046052c4e2810d134604bc4e589d113c2047c7148e211bda0bb40a080fb1c86357c52d9111299a1f042b28e311c6a38e42208a5093a3008c00c89a3025e3b2c0c5818913a20ad470f82eb1c9927466fa82eb1bd9272e0118019134604bc008814b138a04344f18a4d01f237b4090958b1509268e1b5818b0032008c0c789a2938b0044011818f03120b6c16c8755021d26f60a587d9074a449a4d7c8a70ae64cc24d4ca19140e1ccc50d42cb85960f5a4d1c31129f20c4a4cac35d0621258e14f949692ab11848d346138f2e21a2138c3c5041609c40a583a106f60a9c1548613015e02d40134937898a4f62269c4d317c6132c5ed44d389a6131c5ff492d837e466a494cc1f18461dcc5dd492784e2109413549258ee6305a490c015001602fa48fd2ad02d5245e3e885a510e924260a0813f1fc9240e2d1924e91cb43d48e948c184f22552351c6a310011e463cb8791036d22de1d8833127c6439c010488b870a4fe41ea48898b8e166c40d8d6c8473445c11c87be910b0ec41a6472186f61c843f64613841609ac309823c906f176441b4881870627cc01048698bb61ff2417c3550f7d20a6198949a8f770ebc3cfd29d02d51e0e1cf87ec8f0317642d888010d46200a3abd58f23a51d061c1833123b646d2396c733065a23ea388c5a701fe32ca37fc121239d08e64758854845f08bc11c837a8803181419b82a10c0e17ec20046e395921ae435381b68d47196434981168d1b) (q (ReplayFast.packedGroup 6 0x25c46da89b3043626124ebcde91bd6449a4dec0c704ee27344c8897f15ca465a4d2d0ed21e617544d2816a93730f741ef89d693570e6c82c49a5a7fa28a2063c0c707ba26444d289c7066209dc1eb88a721e626ac1e28adb12fd26ae06383dd04ee26444d289c706620f5c453817321e60ea40c580190046262c0978f19023e274c0b38d55079240b480e897f068e0954169904302b21c3ca7349a5818e0f7450b817a818f031c1f089bd02e5031e06389d9138226f44b8827714620f7c1cf8991130a0f5c45488af108e23bc9bc89ab15b226943058603002200642b08a1e934b26e412d83d9134928c63ec91271d96031e4ec89c1018e2644146829312fe25dc54789a4818f0c744de818b0022063c0c483cd15da28c452b839f05b61d6c06389c706220c9c4c549d9937a09dc1478299052a26444ec8ae7063a09dc1478299137a0a544c889d915ce0044011818f03122bb4518839f05b61d6c0874aed93220cac4c24ae7932225fc1d683cf15cb229c8798adba3a6269256cca1702f92b56349871895a71dc49ce93e2959b080402181fa861b0c34184837a901f0174044880e9583197413492ae95730a9ca204a9f8c1a1b0a20bc5fb082d0d6e221835a928b167c3998945116529be2f790c6893f0cbc39993b514dd125e24f84970a32165a4d7c3af1be226bc3a648339066520a17cc37f05f1128e19b84a286e309e41b8422f805608ba31cc5bd0c7105fe1da817e82a7169c0a94a97888e2ae2549c36727252a3e13d927e95170c848dc4a57873e295a52ac39523511ffe1df87fe88ef0cdc52a4091893a024210fc387043d0b9e12a82e6876702d423b42578766095a542c7d91dad2a063ec950c82c3052c0b04a7f873250da53ec14d1e4d29de0c7946e85f30c7c17c44a3878a128a1b8c3ad1d450a8e1b882a294df0e1ca594a69876a52f2533c3292571119e19b8466858700ac1614a51877e4eaa524c3b51e3d290e14c93c4947f176c3c88800944b176c50dc39907861a8a4cfc2a90e511a8e35191be92030f0ca2f46f1869621b210cccf50bc5045653386110c16062c13b811512020e5400089e3133e1acc378897f293e09dc10c8fe1048a41fa4cfc395133e286c13b800113c605c44dc89cd130a274c056c38b0159286e13b8395031a062411e899f017600044f18a1b147e289413b818d03120e5411e80bb0316007c95e949f13ee0f6c5238e8f048a37aa51fc18f0312007c1a09570944b28945248e6d1485286e0c78189003e0cccab849e3831a063c3ed83c306f5267e4e68277031a06241ca823d01323ae44b84901822a299c4c889e30752286c35986b50316004400c818904ee27344cf83850b521fa4480895f11620f4c18e808703f1278e4f18a1b92fe09f44e049ff8fb252924f1c6b30d6a267c13b8001031a063c4f1837b07424bf24f1c7db005e286c480c277139a0e142d4868b0fd250544af831d1bbd0456533818b031a00640c48277022a0e5458c922f047904564c88a6704ee0f344808115147e4bf41d0831d06620cac528818f031229a48af810b05b10456480831d079a054408a89ff13c627324ffc3cd065627fa08ac6b30229240697f827724a609dc3088603079a28fc97e83a1031a062411e80bb0d7e24040c583c514ee0e141bf8b3f152629bc7368e93167128fe4b889bd078a0f244c589d302f639b451f4a7987920dea53bc18b2936259c4548aed167e43e46b7496792ce526a533c2770181299698e824b2875296e1a1803893b30e041c189d894af063c0c4942894430cd45104a4d8b5655fa523ca85000928fe50b89c694730cc4736898b078a25fc37ac27d0dea50f2480c18b031a24022f4c3830bd128c60c7818925cd288e1698346944339b453c4a1f8d1e021caa44a1b87620eb45244a198c22004400c80230c2a007c043855b0ac2284628293b2822b004400f8a11022a1af405f4a179cd200e2508c18d031209dc5088115074608f2508c18d03120e6411e80049413167c4454a0789963592497c6cf098a24ba502c3830b560552500c6d122f91c16382943a93ff4bf45274901879224024fbc18f03120e6c16c49ef8b3e343a419c847121e20ca4d4cb3f135228a24f1c39b1365065e25781968e2313c4388492d866a24b24d9c18f03121f3e16d87cf05b126a65608b3892df1764a2a4967914e43cc87680c4929b0e141968acf1165228e8a8958c909b408417a90908e6f17248ea42cda42a0f4a0bfc11f23a1031698e92f3287503060028173018a213419a898b12ee00144c8817f0e5603044e6891d114e22a487990f90e6e561a060c00513220314426833513160eac1a1817f059a0b4c4bb8381063a004400f85bf02c6030445183cf114e43cc4c5817b1bae26cc2ad89f70dad2136002817f018a21344b3894d138d259e30186150f561d841a389bd078e0f144e9897f07e22692480c6e904d905fe48089c702fe0ebc0628005109a25bc4d4896702f527862e489df8b3e178a4b3c967063a15544db89b2935305fc062831d135125be426817f018a0c741ce896f075e26a64d5952b1aaa27324d1c11f2b3d25be0c7818902160b824b3c37f0702281a480c0c5068600e419e831d000a26444bb8985131605f44dc83ab053e35544e6859f227a1d344d589011381253601c817a9203062c00880190312) (ReplayFast.packedGroup 6 0x12ec52249fd93ce229497e83af0e7a2b5c56883a513ca28b425d8abe914b0f9c1f588a493cf1cf44f349f794c24b0458f49f38b9e1b648dd957893cf133c4cc44bb81a212ea1b5c36b06c60eca4f2c3c90765278e4fe885f161d22961c285a911492766585885f87ce0fb442f49d787ce0fb44d6885f8b4e03ec42f91bc904722c4411941f079d2296452943493a70c9ca9549cd8c2223d429b49c7a7d246d24e0c993004e27524dec3a5076512ee1f483eb0ba612ec0b649b9916230ca4d9c15102e5262e4c587be91b34d8c36788d893530cc40104955936a1f4c4aa89c88dc71f441f683eb113e21144a386e313f526461f683eb0afe216c0b5498b90aa453c36c495587d214d44aa4971870a526a4aac3ed07d6173c43a88f50db1252e198952a922f0f9c1f687310b4a48042f948ff91fa216c6eb482f8eea0ed409487d48a6b14d49db95908f230e141d7894a8e7b156c1f383ed0e7a23a44da85cf0db223f442d95790f2220bc43188ff004e245c4f385a7125703ec28849178b9e1b6447e885b074a0ecc1d487be91ff0f9c55b86370e56482c0b88a0290c7173c36c88fd10b61822417c7910ab615844da85cf0db223f442d957902422a8c013933716291e462ad85610e7a26d42e786d911fa216cabc8791105e2c3c55185ad02e227c2417c3ed07d6245c2d38ab102e227f23c8c5cf0db223f442d882f0c211cf62b0855b0ace259442988a911ea1cf42b986d916022c7c2d285a7164627d43ec814b074a05c455283af23aa0cc40b68a870ec22c9c40593df2876526c530824b070228f44508a148e7b15842ad85670e7a174c2e78af28f0305c44fa473d91ea214c1f683eb0db22c0458f86e316461cf447388f1113e213c3e98b27004e2a948de91d513ea2a1c1d28761878e0eca39ec3e707da143c288872b01f635544fa46e387ce0fb41f587d10e624f1c47f46d987da0fa409085368daf1cac31b45178726488228ac5150aea145a35fc15b29d2044a351cbf50986300a338c3c5037e09b44b3836f063a0aca30ad0f321da2992308c3eb07da21d2305c3c528a514d62ba85730ee214d2301c6a5003d029e6b680a712ba15e4477866c8b1316c43e487c30fda0d749cd458386420c9465c452daace45b2087c04728c6043a26dc2870dbd0f461c083d0800b0f0c1cc85bb0009136613f8a06896b0ec450444a9895203e407e8c48895330d407d8cbe836b091402f81b485770aec431819a894718bc34a801e8943186c39e4005800a1a8a240c0051435119e0028a2488c3001451f445f800a2552218c0050ce1100e00287908803001437143b3800a1e02138c00504e10e9e002840086db001425a4301800a24aa173c0050b110b460028582857b001454042b9800a14b215bc00509b50a1600284d8850300142514255800a1282129c0050901086e00283b283cb001423341bb800a11820dcc00508bd06de0028a84831f0014218418d800a100a0c5c005074d0626002836c822f00141804115800a0b42086c0050571040e00282b6818f001414240c1800a040a05fc0050501018e0028252807300140f24029800a06ea013c0050371008e0028116803f00140db4019800a009a008c063253d00160028175018e06240c680c1074208f40ad8005022a0064011817b27763abc7f7812f043640841ed813d2101001608a80c70182063400c8023031e062400286b30746285c11e800113fe00444c889c7138228e44e982e7025e4d6c4c5401182e227ca002c0c7018200140088171005100464c880110072001406380c10d6a26cc4e68115003e442436c401fa99247cc2d48aba8023001408a80c70182062c0c781891d260e6c35a8011063a0cd400f82e10e5602fc08683d7114e22a487690f923e626a2086c33f1556288455a40bf818e030400286b500220cfc0c58e931365007e06380c1000a063435a911d003e4af2008c18d018e030488e801f257a27da002c9b9018e030410b860b0c06062c00880230c2a06240028255021a07e40fe868f08720af43b080be857b062c0c480c7021a07e4060800504aa4bf415e410d818e0304002825525fa26f408682bd867e264212ac6110c0602ec35f410d8c0618544dc8761018e001436b8439137a030410b8011004602fe00f80bf25fa043424485af13220f6c52384a90b1e14bc15e4005818e03040c68189000a447411e83a125fa09544b849bd9372031c30586030316062466c81fa9373031c06086110c060634011818f0072296c6c989f7223a1d5472c49b39322176406387db018206340c492fd02960e842d986b5047a056c50c82e70bb2031c30586030316063430a818f031207e40fe83470e160b843fe875f0aaa185a12acaaf0072095452742bd8c0618543b08011004604340c482bd15663fac0018ffa800b031c0c6818925b20012472c8e5232d26168ea90f521c525fe3698c7892ef029473e8d8692e34bf44f240d58b52222a063c0d5051e031a36cc3d72ab20cac53940c781aa0a1c06386110c061b0206ac0d5052626f21efd0e3023e39c2173c7db078e449a12ac9351555086e0a583a1224d035606386110c16180c0c5861501aa26f41f083dd07be275c4e6897712fe1f441c783b90436278c4dc912713a63a3c173825513161b648be421b8fa225dc0088189003e052c7328ecb017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc2df877b0f0f119c4ea477b93260cc42e4885e8beb1e444da419991f21142003c9730f22113c00381990a1e17d447c8b1712022a9a2fbc59f092517d659189011561143e1e6886283331e444b9800703322d02249c3ed07d6172446f4199889e23e4598400793aa355439583a52812124c22783e707da06640038b1716022b842cd850f0d7a1ac44788a1513722c6a003cd55074a50242df92c10fb2052c00385db0e7a012c25381590a0246620ccc3a52812124c22787870fae06642cd88fd162e1dec5534199874a50243c38d550e56113c1f383ed0a1e239c46b85f7033224042fa86cb154e171448b45f79aaa1cac1f683e7074a50243c3850f11d2243c2278b170bee314a3ebc4930fae2c6c3588ae08faf0e94a048d550b7e001c480873d0d622aa23c3cadd16022a8c3bdc5db000917de26589b50beb24045504493892612241d285bf089e3554a04872b08ea23f42fa8007162e172446945f5891223f422783e707da0fac5988b15166a143c26887d711d9001e39f862f0f5617dc1f380070bea0fa43c381990862108c85890730ef61b5c4a0909310e60bb496744938912113c1f383ed07d651b46aa811511fa1cac4bc850f11da23442498949162e24ac5984979960224ac58a4949899a130c579892b0abe2b5a495c6e50331245e1f483eb099612e247cc5c911f105f6227817c91fb113c47e8b030b462b8a47ec59b0b3a2b7247cc3eb07da1f442cf8875121e277a47ac1bf13491e46090879090bf0fb41f585e310be24341a7889e9147167c45188b291a70f9c1f683eb1dd2237a431c44f02f5217e1f683eb04320d5446f485b8b3e273a3c8c45107d20fb42e18537229e244447e885b02d60d5442f859d0b3e26844e786b1138635ec4d347818dd2521239ec04b02b2013c36cc63108351b5e3e487ec8a6b01149ff44519376113e3c888d302e214d422789f510c6280a227c451089e169c36b83e707da0fac3e9889f11ce24aa228c6d70a6a1e44593812108a11b5e29a87910baa173c593453591a605c43c04451889e169c46983e707da0fa429b885f11ea1f444748b410dae143a227c79108a2245c55285cf0a6a2adc39e8a9d0db223e447e88cb10b61efc8ea83b914f6289c346896f155a2aa42278aa0922f14d40b889d50f03009c4e787910f0226d246cc28914d91e0641b876b0b9e1f441f683e907d6048429f88f510ea16b44b945358f2211441f683e90a6a2a942e683bd0242245c3df4535877a14d42ea898a8a6b14d43c887808a6b234c29a8791129223644318b0092931e444318b1e91b353b446c85ad139d23663e9879107da0fac2ea83bd10ea214c3df89b48a6b23641f485350fa60fb41f483eb0b9a1dc498748d9936a1e4646c89490b56155422883e707da0fac4d680fb0a22239c478884f128e46d44e7834f0f2227024a4c8d90aaa0f9c1f689a1135a169c07d851111e2213c4a38715139e1af44bc48d992e605c4469c451132523260ff83e103f9217e1f683e91399174646985148977404434744518e7a26644d3845111b20fa41f585d3066212ec4e185d10cd2132422789d51192232c46b894909721edc3658990897712ec2aa86b110be2362227c3e707d219a4264844e93231dac120445188a226824aac2a10565245e8dd85368ba313242e848d9897615744e445d18ba20fa41f588d88dc710bc9ea86e291ab16ac4e846e38dca0902228c451097727cc4da445188a227542aa86e3097615542ae84890806272442fc9ad122e273a201c5b30296175c6aa862f0d3e100c12086e5021a031c38f8091090e3b040ac44bb8976270a3c8c5d5113d1b8e4eb89728c234c9c288445191aa17543e9873d07da0fac42f855d08a218442d589d9113e229c4d446118baa0ec43e984bb07da0fac4fc89f113f6168c3718331113e278c45386b307a60e044ed44518e7a235442f855d0baa0ec43e983e707da0fa41f5879112aa227c3088991114e23244738965069a28a452e8a6b14a6143c28887ad027611424aac5a313591e4639e88d510be15742ea87d309120f9c1f683eb0f22229c879889f1e32168c5418b0b066254f4452c33521311e4639e88d510be15741d884bb0f22168c2d48b0716162c3c19886b307a60e0450947918e7a235442f855d0baa0ec43e984bb07da0fac44f86111322254c4b28a29114a2c1c58583310f220f4c58783810d66284a452c3eb07da227c473839d0b660f9c28785110e5604f445287ed139d217e4f985d507621f4c1f383ed07d62c042b685a310be227c4c889f5114e239c08f834d0a1e14445438a610e5603c41ce8337280123562b1855512a922961f683eb0b52512c4b844bb8e7a12ec45285630aaa0f9c1f489f3158a2c7c2678e6d0cd22a1c22788c921e643b498e9337287628a4a1e80c902321b2c3b593a91479229625d88a50b461cf41f383e91586133c4f98b010aba2c2c73686691506113c46490f321da4c7499b943b145250f406481190d961dac9d48a3a914b0f9c25d87d307d60fb42ea889f119a279c24944bb93ce22944e789fd13ce4bf41d788d513aa355439584bb07ce0fa4334844f1196252419887b891ab4bf41d289e7075e1cf41f383e91cd251b46aa873f10ee18bc859843111aa09040cc93d491ab0f9c1f58a75162a168c24989c511a912ee1d289e515f2) (ReplayFast.packedGroup 6 0x1af45f785ab1076301ca0486b3182e3054196808a907703fc9bc8881108a0c7418f883a824f138c60c8b57096a2f3413b812701a72dc413f8c1510c20ef46188d87014a034c18e884510770ac45dc4127824e2d5a271cb57096a2f341c182770ae243cc87680c5037e2ee475493e0896b2d5c13b84e3183212d45ab8ba307121e6e1e093a306061e6a25acb5709c630641cc83c104ee12d2405d0551825138e1e082770722138c5d1857105e62ee449a8c1706760ac22b8c95327c1138e1e08277072612d641d83e2820b306c082880b12722f3425a8c190baa0ef45d1837f07aa229c87687f70d961fd4879931d019222bc47784e3182624ac2b88c170ee651ac5dc45718d622fbca368c070e7a0a3c515908507f22f7a271c37f12561ac45f7859d10bd12d65d18bcd096a304c2ea83bd06fe0f5445390ed0fee43cc98e88a921f2138c2b880d517dd138e5d18bcd06fe2dc41ab8bef17f619d42588c1509c60a3c84449399272306a4b9c3c10baa082c14486bd1d7a2fbc4868c7492730a349d18938927f0f0410582891d7a4a42227cc17116643e42274939977204cc9ad49178522167c1e085d504161ad475e8bef121a217e4f68bfa901704145d18c1b077a2d5c1c4880b179a217c60c8917125724e460a4917877a1acc5b8952110c31ac45f7485f8b5a222a405cb57020a2e8c60d885f1832202c60b8ba314d224fa42fd38116e2245c2d683c10baa0ef414880f9126a365c9518c17108a047c75e8bb906c2504a405c39927951e6e60b8d991771041660d85d5077a21840a5839d1256304c0828c190fb239a460b8e6d17720f1415088a125420dec5b88205042205c45e6880b06620e0445388a91e0e4bb448f90ed10f2032436581190fea1dac89481cd0396031c16882e103224d82082c5d5077a05c45e69559070a015c45388a9177243cc87690f9078a0a8499b87f51a4604643b5831d10be0c6c60b81cb2a56301c27e810501621e6a495c861183617744958c19128205ea4a4c9851771250677a8c171cda24fe9d18bb8841308247de492b91fa12d45e648fd90b62dc4324895321f243cc1f48f191771218660d8b57024e2dc41c69055182623f460c8861182a24ac5e68939a1d62fea495ce69182e242c6038e6d236a2ee442383e890c323f460c812716e20ef436686b110c123f60938b7111fa2f343668917982a24144a990ed280e2fea366c393127e1b347de48fd8b5a0ef4445420986660822469ccf318e921865f795211799217e19b8341177226145e6485b85124b1441dc3410d9b0ccc60b82099cda2ee2093c20b1e560a1c88e8bb901323ae460c86bd17de034c5e6833f2589034e2d583bd149a2184aad408b847e0ebc13b827f16e23cac1058bb901162e8c88e809901a62d5c526861917de1af460c40d384fe2dc41058277047e3cac5dc808b174644742ea80bb17de015c8ea838521e6306448680d318ea304a045c5d50fa60ebc1bf829f25da526c48f86cd0d9e229c09390f31136022c98e40d38d66305437a8b8b1e562ee402b8e6d06fe305c7348ba28117022c069883b0411143e1d0850f18321acc3b089e51aaa30545dc8b8b04fa04cc08f83251c9240b41269021174608dc16993d08a1f0ebc1c2850f182e1a345dc811f064a16dc48f450f8a1e2e8c1c283af066254aca4d8c071152373c87c879ba86a2fba3c8c8e517f5143e1c28791182e0cb4a4d88a921f2143a3c8c3850d1a2ee418f949b114e43cc8ea85b78ba62fea2b8d0ed17f64d8c35a8c148a1f1ccc8f3449386d2348a228c35d1a45113e5d1893516ae22a448793df13c22f341f5c17118250fa6429896514524cdc3b5811900490f9e14b941283030efc199818082fb0e0c7884007800e11442d085c902fa0f9c24985e30fa20d54486890f21ee43cc42381190a1e2ac40908d9723aa2c8c5388a950f3600921f3c17d08a20fac00385a116821f44249417d88a217241f580070b420fa424985e306aa0d3c486890f21ee43cc423815501e205f46cb91d5027a29d454c885f0eb627a455b417d87ce0fa400385b708ce05440be43e987ce11442e483eb000e16840a8844f07d2124c2f188d3069e3c0c4878457108e05dc2b88901236a2c521f3c3e708a2172400385a10bc6243c423885b0b6e1e44a4189f690b7001c22885a1092617241aa83e71a1e001c22885a107d2216c58f92c111a63c0c22b893887cf1eac1f3844f0ad50f9e00384510b420544227849302ee16dc1f393c30a4a3ba21f6c78f00490fae22885c7000e16841f683eb0fa6237a47cc39905cd1a063aa89e885730ae43e68681263e007a42dcb0114c21144003937901fe2124475885a91eb16dc3f6835f0d6e1a940dd845f24620952476c3830252173c48f48bf89fe395241cc5d301a209f416541b78fb6200c41c835d036e1a542cb4863841e08349d945f79be223d445340b78fae012c0ac40b1816202dc00c4007800e114443187d30bed218e0038451139e218c35889c3134e132c439d1b1280d218e4d087d30b3a124a42dc3e707da166c28847d7809e4ffa3c3c3bf0ba11dee0e3801e8ba30e5c521452f89f216e42ab875b021613f445f852e800f001c228419986fe1cd42e883d2800f001c0cc89c88beb355434f80290dca184a0ccc5f50332166442d878710c506660cc89cf0bea)) (q (ReplayFast.packedGroup 6 0x304c2e4808b043e304a045c257024e027c04580270a1e2f3210fc127013e095c35386b90d7a2fbc6aa808b0d6630542df814b07461f6c63a890f119e087c5c583c9041627fc3908bfb04aa367c22f8099097a056212bcb5705662f341c183af013e049c1d1808b10161acc4f28c15171609f41ea8257114d0ace0458127004e05d210fc2571219049e2db8c19013e022c10f8c13024e143c0b88bcc824f2d5c0938bcd06e230541748b8b0566022c1e4939b17f61dac04f820b01160f241d78391042e26c40b6816b01920334067810511520f5413b826b09b606c45dc82f9174610de397911c85d309f43c8412796ae027c04582e917160a249b88853024e475460b8bb9126a29b45d142e985d22d5a093c68d024d0dc65ab808b12de2e2c174cbfb05a7474c159d37110a5087e10f8c1881970174065810484af43cc8e98bfa820b211c87c8104843f027c04587db20aa052c1d0821f17160f241058bfb06f6095c5e6838504b63054265915c84b70f24374828b0b0a44e439286610319095e04583c9013e0e840a587db04160dec14e8bfb0b3e0a2452a831d04ae30541ec890d121e4e1487c8bb91142504c5d188b3182d095e1e487db06f61614588825b0e4a0bfca80421f8b3e0ee45fd816581a252b20abc3b9099603449a5409f81162dc404f8157179a0ebc1c0821f18320e94159857b0b92304c3b089e51aaa2ee45c5820704f20dc49598099114e056444d8257053e05940998ba3064a0b4c81642b3813e087c60c83a502ae2f345b8808b0566304c3b089e517722e2c13c8984843f1f445b88157179a0e041d7809f01160acc60982e9182a09fc6f8874d115222b42d290f91266301c3f2821f171651245fd86cb0e0e132425a421f840e0dc410f809909fa2e8a174c2b31826055c5e68b71011625bc2278b8a8567055c8284179a2a227b20abc09f02962dc404587db072e055c60a81790b7e009c6aa8481182618bc2e08bfb151e132c5c582b317de13ac3618c750d26084c486819d21e647545dc843724aa0bfc5d18c17065e428a159c08b02f2009c6098157182a2fec26585e7013e022c0bc80271826055c60a85bf09022fec26586a50b823554317890d122643cc49991d51772117c365870704ee29420bcc09f02e2304c2e48157182a2dc460c838f22ba132c5fd4157813e022c5fd85d302f2306401386b118262fbc355869f0b3a27b4486890f21e6233c8e98d9f17160264374829102b2117c0ab80f1177217c45d141798116027c1cb8179171625bc7de858518260c743b5859f04b62e8c2e88945182d096e4b78c1305222bd4a0b8bb882f32fec2e9809f23a643cc486817113be304a04fc5b705d22f341d782b316ae2dc404589b102f2305413f8df12a42229c4548bef21e6211c0b6816b09c62e2c04f8c1313ca51241cf86eb0dda2e8c9bc8c07005223d44a4409f800e0ebc6f888a9108e09fc12d84d90bd2560c070809f101d138e5b88179182a2a3c5fd417985d22f345b8808b17f6138c5c5896f02f1138e1d782792a96474a174c2b316ae2dc404580271826172412d82e9182a2fec1ec890f108e138c6cb8ba289c7242c38a8c0685d3009c60986b117de2fec6c3915313d90ace5ab8b7118320acc5e685b70b5a0ebc3a68c15071a022c2278b8b12de304c8e585ad075e1d3460a808b089e2e2c37487d1071a09dc2b890f302da05ac0648b1128d608145dc889b05d21862227c2790f210ace5ab8b71183216b42db82b32a222e8a1f5c90d0bc50ace5ab808b05660fac60a890512ba20842278c13238a1b2c5fd90ff0e2a132460384b58ac22f7a227c90512ba23bc2d683d917f50fae5ab808b17f60fac5c5896f02e90fae1c987d1071a08fc1dc820723a6034406d88531f9620441f0829d13010ace04582770ae243cc0ab4209867e283a0abcaf5024f47545dc408b9836022c5c583f117f5041600383910b5a44340ab943501c200cc41840d387260a844c083e88117306c0828277024e022c5d1820916e20e1c0698c1504fe1e6c5e640d381162e8c1048b71070e034c13b83eb179a0acc5dc831f12ce06c40e182f9022a2492159c1bf0566259c1968c1687d72e8c5b883870f3508260458ba301a61acc60a891712e60faa045c0d301162dc41048c1504fe25045e6420981162dc406983a50baa3bd460b8209179a0e0443084e31771022e3ec80d30296228442d8bb9179a1acc60a83250115049e60d810501a609dc60c84b516e20e3c3668ba3024e305413f8bcd072e0f049d18bb91b324f2c60b412796e21b345d1838f01a609dc2ea844f179a049c60b832d1076259c0df8bb8824f0e3c13b8127056717541de833d0ce20acc365836f0fee1b7c4b580c910b24c72227cba302e2304c2cf844f0ba30f042e846cd81a61b3460a827f179a23f41f546cd8baa1b345e6885f182e20ec5dc886185420cd4159485f8d9a2f341c7834312aa049a25acc191836041406984b517460e2c42f8c1510c2245e5e68f2b01160c7c5dc4861927e05c42cf8c1290bf306460d8105096a2e8c1c580d310be2f34795812690bf245c1f544b58baa216c5e684b5182e20ec7958bb890770e14271d3c121ce21b225ac85b179a0e14069814b03ca049e02b8bb881a709dc5ab84b5179a138c60c80d309c630641d18127174612d45e68b5704ee) (q (ReplayFast.packedGroup 6 0x5e436489ad0b92029c52689d10bc6484c51c890c82f30f6c82886b3135a28f42e48297072a504c0538a4d14ae178c48686b50c2a4204996817894af26b451e80a7149a0eec9f586cb0abe1f2c82883db052e177474b4a53935a17242f1890d21da291431e8ecf149f505c5da4a4d97262e244d28b7c82f326b40bc8bc0948f2e440688c00947b41441ed8a3b8bb646fc35789cc925751dc5ca43dda82e2ef2115c6bd07ba08ac495497f808a106a31ed41717850f6e06d85dd20a23ed431e83db072a0a4c9dd8a3b12fe1af42ab8a3c948b2dfc5c88e6d172925fe06e89d912fd28f64d68a3c9477176c1e18a3a947b172405386c913a2178ca3b9213121a2dfc51cc615211d18f62af83db87b641441ca8293277617747da84d309da42247ee863d078603742e4817521b238b412580f1147118f61ed85dd265241447da84d309da3f741499089072a4eec0ba85c91c5a03c431e8a3901ba092c86c43db9aba41441ca829307b60f8c1e18a4487b7357482883db147a291606e897f889e16745f88b8512fe2faa51ec5db147720044018797255d1d46aaa94ed0a41113e51e8a3b0ea22ffc2278bf0947f1e54a464a3d971e2e1c6a78b94947730a460284b517ed28e65be85f116fd28c661484d117ed287e0c5880913151fde428820b03a607044c580b528e2063205cc3950512082c05c86bb0782470c6bc8a1f0cba51c4349801e880f295419f839505124eec1e093c904e61fda01cc33f0512082c1ca87252792519c4d48a0703a600e42034a2d8fb216fc51649cd8dc211823f5c7eb205918f62ed89cc8817102c23d4247a112436481f8f9f21ae41ec836938b0c7a091c5654a2d8e42217a513c5c527b12896341801e884f193c213446187861182510c3bf101d02ce10580b904161aec0e0825528e202ca138c2891af2072c13847f787820a241058395055a44cc3fb8406943f35e40e080b2943b07340c64a1b8b3a166c6964a198bb63bf227fc4ff094d285e2ff913492eb067c4ba911c933f13fc4cf462da4e618b250ac12b157118b631686550401267e3ca899e8c5b080431681f8942717ec8c94a09829a45da490c92125a1281e319823c9407072c09692dc93fb163ca48837a93f7006405a809693f3167c2ce8ca093ef0a7c07c927093eb176ca2a49f38e3219dc0c649f197ee130c60249ed87560eb463e49e78e62485a4f1c4cb174d18b6316868e9377484c4dd8c0c93bf2d3c5ee9379173526861c2838316b902ce4d080b30031276e0e78b5501f22e824ecc9d90996130c5f849d997fe13445f549d79702474c5e449d58fb6082c53c49d1985630344d28ba8938b0cc4a91450d8b9254a215dd0d521a6401485a850d0c421c6c15d49c38d3252722c1c9c50b06270c66b49cfa976200a4e6c801100650c46fc49c58b0627124e4c12d025600624e2c331065632d24e1c32f1959247648e8bc293832e4c1f88c0282f32ecc5db8b97176a05e46b646f98742052c1bd8ead04161be24ddcc2b0e722ea24dccc03173e26945fc40a798222eb407e8c2f1822029c5d645838652160a4dac2a1063526c635d86a9003d26864d08018935b167c2cd8c0e9353082c143823c8a3f147c25545138e62144a163c02b058d269e7bb8a971ab642aa4d2c0fd014d000e001905e9343076499e41a184160a1c0d0442d808205620e4c42d03921992057c113003202bc0ac499989fe1ca24c9c01d0a024eca3b2c00d022605620d0c3a1034102d605780b48d731ae43b249798b3625e24c8c2a713fd262e105828b047925e62ce8d3092e70c8450e495587b60cfc9c84949837616124a2c0170016044a0c7c18f0dca06723f5c13b1fe50b262df83c102960e643ec820b14aa27fc39080e5059112f62df84bc8593052ca8489fe845716fc0a583990fb2355431786a704561fac39082c90ec90c0e149830292833e747cc850d1f1124fe39a87b8927344a40e6846a926f072c894492b846e0562074c0e904d5066619580fd03311e162c287850efe0432492c6b9031d244e0c7959a832b166c2ce8d28816b02d400c41938326065411944bd922e0f241d2814b0fb23bd44898d550e7e1d2c348825508d6495425e82ad2aca0562489c3a51aaa1adc142873f1225245e35c84011592244e12a87852b3523f63bf825490bf1ae4353801e90271b4c49b4767864e1d9a2fcc921245d08ce40985f8845308a4119837a87bf0ebc1ef485b8d121f32407c7dd2339001e003880e8013001c0044817800e205a403c007100d17e600385f89027001c409484ba63204c241dd56d25a120c62e987f087cf0e541f3480b852e212a3fbc80929111fc61da811f0db703ec951464b8db61fc432584b8824f0a2409347e5a2a2179a3e7c32f1289185e70586168f370e2cad44791852e2632397c3251c0d1b36150898081a70ccc06946718b3e2bc44f04661868a40b22f4c0252aee1ffa2e8c0d11f6516de08a870f0a1f1e1412044e390a621544088899298912d62e984b489b30e8c1d944b58da603448e9916b126d113e2e384c306e311fc8e980d10dba4f5a17cd4b923a90ba61cd819f05421f3a0d5c39520b20ccc0dd81ab1cad04d61d8827d21d2369a074c0e902690ace1d883811d9e09e48744257903622ca10fd3cd22a219b209ac0770269049e1a092c4813f132ca0d408b8116) (ReplayFast.packedGroup 6 0x176c2ce9455025a178a227c90102f506f606285dd02f617242ce85e5121a43cc8ea85db0012515409681bd11a65174227867923b22d2a227d1d9178106f601c91d916c904b68ec897c818b240c2ee817b018a41541cb814b00120f0422787d9121a43cc2e491d5119e2f0c1468339037e28fc0de879d0f0a04ac096830b06f611ac1088627003200fc1004785837e0ce414683c1121a235c49e939f06de032413686cb0f0a30120dec1bf28ae0c4c08c81bd1525233e87985c923aa43b400493a3177a501c5da444f8b92243c87c890d21da00e4273864b280e134422740c5818a415400485dd119e05ea4c4d57517a9233e1cb93ca818b03144814233a0aa08cc00440c58bba03140bd455f878a4882119c29114a1031682a80090522243487985c923aa157c0628a511785031634f80090522243487985c923aa243c46790ed266e4c74062943b1452047408d864514ae4e8c5da8bbf176e26241194a57838623e22afc009121e43e401c855f2746139a27bc6e709ed1b7e0df933b0dbd27ee2df869107f927de19b92e484671db4261823293e717244c3497d921a43cc8ea8bbc920717242ce85e291bf047c1da89fc8f4f047c194879e8447361c05282228f1730dc4c38c408e2f211c38a469d8e9e46141a0810d0d121e2c3e643bb823e2f020b2c3bb0fa6543a004c00902ca2e1233cc5bf08cd059682880090cf2059233ec3e11f9919e62cc852108ce19e45fb43f3871e171c5f9821f0bc628e45f6890f21f20fcca21872b173a042c4f444cd943e027c5f8416580120ee433c8165099919e61f88bea899b349ca0b89f2801319e426680090cfa130c6018c0506ae254c8ec90f30e6e2ed233ec679099a130c00487a7180519e626684c300722db2325cc2706ae2dd2266c039001213342e2cb9316c251742e28b868c2b2d94a2e8bc08abf18541ab8b6489cf30bc1ab8b7a899b002401c85e7121a43cc8e985c9089f2db4a2e8c028493187c222867c839301dc09740a38d3a121a004c0a3099a002422780a313ee16742af84e70492414477a80390d5601241dd93eb0d9604543c5867707ea072401f808689cf27dc05180390bba030c3258a4d09ce3e7a325c0390abe179c4878847121a43b4325455fa0a227dc051844f0012179c48788e9119e53b4ac581151aaa1cac2af86770bce243487685dd28761b2c27383e48013028c00484cd899a130c5ed400993ee1674124844f20a24154359859d014600242ee8d5507764fac27380db1fba4b6c125815920124224a6583e11ef20504851464b9d9e294a004c9f70b3a092422786b30a6200222afcc9b1206329a227c0a313ee357422744f78cf21c62117c32f1519028e2af80a3098627dc828839913b227c4032822e8147157c4fb90510732167429885dd0072092405184eb0e2e13dc004c59d0b8e179448690f316c2002498e44f78b3a171c2f2890d21da3b3c9dd822e8147167482889f70072092406d85311fba113c4fd8b61001316742e385e5121e233c48688d721da43cc3e98b87172225f423f8d9f28764cdc51480cd019e1db446f864b0146046c11984f7001127ee12483bb1b861b2c14c89fa889f1674227424981b617745228fdd09d61c5c3868fcb1fc22e54124850c94a72d4c6c38b6c949b2d7c0528b7a944f1b3c5c749fb8d161c6234ec69d06f527de82884670b7e415225bc13d096d258e0ec89fa85930b240ac48ed876a23b23c2c4c3144d0b561c489f6858f0b5416344bd8f0a12f20c7c605031d027e2e2809e8a2f0efc28b4675870219d21dbc3b712c50c261849164925b00e4045445b88b649aa26dc20b09b50e9e1e2892c863f0f141d3424d863e0932166c3830599247e1d7891e843708ec10d49638246258a15ec3a50579287e01c8b6a93fb03e495143fd873e031c3f643fb8b3a166c69542338b3a033436a93f307fa0fec11949f3a3b23382460c0e1000d1fde1c088c0885b1b445c2440797fe2e1c3688c04845f2ed45f59057180105e601f901281730b440ac4049835e01340248158807f00fc216408f8226023c0ac40a783f64aa4100403980721ad42ee9051014e0a241ca83c100724ca410580b902ea203405d8407045e08f201cd051014e0a241ca93bb014e00e482885dd26520a241ca83c107c6082c0bc86af0586382c50f417993fa029c01c89f520a20a241ca83c107c605e406486b313e505e61e08395238635e436587f70d6605e24fec0a728b6414201cd051014e0a241ca93bb20a217747da9051014e00e406485dd2652516c1ca83c10416203420389d513fe27ca01cd051014e17749948fb51af2470c32e945b05120e541e083e3041627f40e989a90d261bbc3ed85db100227540b0803894771dcc5a549f38a421e441de94ac82f314840bc85c713e617946ca890f17824dc45a549f3a7d628e41db84c317690f6e5a383f116a5029e82883db0d660a5c1ca80a714764eec4f94a45972a034460240a78ab2029a51ecb910ee62dfa51cd55317e527ce52286150b3e18f4a0b83f1176927465c88b9328862df23c8cc2d185e19c45d64615985e2f047368c2a82f330b46178bad126a2d7a053ca3d20a20f6c14b80a714da05e43598a5282f341441ed82970bba1e4435a86b3135a0ea48c28a6d147a18f49f586cb13e6157c27340a7947a41441ed82970d66)))) (q (q (ReplayFast.packedGroup 6 0x252400481a9011627444f5897d13f6096c4fb49fba452260c66449eb93d627de829922919cd27ae1d2806493a348a450d497da452341a1dbc9490b3e34bc2ba9055001206a469b81210c120ef487987d5114e1dc43bc8d3f19d228d466588851a1206a466580091a6e0e5c304885511320edc0328ce892931a8c0d48bf6927b339c4518ce891a7234c42246cd81f20cbc94a464b866e1b321e7c32b06fe0f3a308d0f50fed123632581530922123430848d391e64452325c8450c962122181c08b0b7e12042e085e1121a43cc6cd80c90786355431783a508da0c0c42d446d82961f6c13889d5238611b453b485b948e366a405c3991dbe49543a592b48ecb03e494a468798020c8c5da408f8d561a7c359839702960f0c3ed845f0dca29f447c810d14420854006808e85cf117c3728a7d05ce043440790670eca08522b4c5c911bd0ae63c492550d0e0cdc37086e5057215a23acc84127b51d3e588911315d51bce09187792229192e47589ea81731d3c19b86ab0d3e062442d401d8a0a007400b9565017100a634f80291aa9185613e8c268b8b0cd48b6459d8d3e1aac4a441a999f206a2235d4bb0de619743ff41a98352414212dc2a1066a4a9a0d5cb551b0e2dba0d4c25b035200242ee881b03560d5e48590551dea15aa106cd550eb2052c1c9905914da1a5c4fd870f08bd06ae2358393035616742e185e3121e43e432589d1041a0ccc50741ab8b3a170c2f1890d21e60a046cd8dd7019206aa12dc1a920aa41441cb846b0786052c3ed859d00121774045825b0b7e4f0c317835709d6276436186970d260dec0ce94ff07bb048481f43578b7e4f0c3178049072e002434f818f06ae1614011802928e9063e2df93c30c5e063c08a43578116170c2f1890d21e60a04032954484b716742e185e3121a43cc1408d9b282e032436281ab8b3a178c48790f906ae18542e282910dd2444c7de41a9835216740d59417175d06ae0d4846b072a06ac40d905502962754405859d04b608341ee480b8296082c1ca83c3192628b2106c5c30b3a343ca0b83492b522f020d5c1a90b3a002404585c30bc6243487982812a8906a623587db0bba234c0d488d91d6106a62ce8009127a234c1cd846b0666206c405905513a23bd44be4013878e1f6c1cd82a102960dec1068ead066606a40d58013004a01dc8cd49d18b861674687828106922e4cad48b8e91a711ac2ce800911a6415482887db04e2022c06485c324b2178a404c6ed1011234e00488d320aa022c4e8859d127927c65cc832f17a527462358a4108d60c742ce85c30bc6243c87c88cf12fb00242ee85bf0c1e4f0c11b91a502b1234e2ce800911a624f604582811701234e2ee88d307ce0cec27589d92145234e2ce80090116170c2f1890f21f2177446786b309d6276419c90a2919f0a044e846178cb2185a43cc2110abd20a61508335033e0b649498d9290370024045479b833e26a22efd24327e2044a261ca09022511ae82884c308d5139e090814688d71e6c00490550116170c2ce846b0bbe2eb477a881b09cd177e235879b0012415404585c30b3a178c48788e921f225f4273446b8f362dec00490550116170c2ce882914625174617846b175a0cfc004808b0b8628c42ef890d11e618f415092a7182204841408623172a1dac1d3446b905230a43cd8b7b146230b400490550116170c2ce85df122221044878879121a43cca2e8c2f070e0cbc4698099268a5594a118b95051a18f40988d9b067211aa414d0550b3a0e5c032863c8f37233c2ce800920aa022c2e185e3121e23a449e8c291052170c2ce879b185e25f6a768d5518221caca5f493d87ce18f2467c59d001241540458c2d0c7a233c61787d91279233e2ce88ce927b170c2f1890d21e60a046cd8b951207032413848d382b203c49ed48cf914620a65d6863d050223645ca46a380121a8a3c7c29314a11e2e07e92988f0b0e5c03246a3858e022a261c00901161674163435789861a8c1ab8b6c891f123c288437986ae2d7218fc775208d0b1e1de8d0e85030ee4687412b83ca0de44bd41078f1e0f140a5839d066e0c7c150918513ee280c950801f02560a04943810700320b6c10882c68e5f1b3c8be46e7875e1cba2d0c6cf19fd00262ee800902f512de1c185a10b920ebc2f18219096e43da324d0f90c9113362d09416837b0e0441440c5a36a2fb2004c1bd001224040628bf6837b03140de800917e22fac3a88d4e801303140de800920aa2fdc5f584cd0cf22fd2004c3bd018a06f400489d917e22fcc73685e7121a43b49f393a319c10fce4f08233a2a219220dec233037a00244fa89f0846741541cb8009279608cc01c9055001203141f98d550c5e1a7c373955514710fce82a80c5143e14841f944d18f16312a0dec5dd00120f040de84d08bcb32c4a418c4089a3415400489f50522031426885c90bce243487991d514a233aa268c00920aa00e406284d10b3617946aa869f0d5608cc3738a1b1cda338a373c52f009200a22f2c59f1a7e39b49d18ce889a3171c06285e5121a43cc11991d517650fce1f98bf4844709fc111435387020dfc5b14223870254841a98222809b01340fe446b81924e7a0ded1a3148500a614883c10052295c373867b03fa09bc1368069247608440608158825b468ca0940c5818a00240de84d10b92) (q (ReplayFast.packedGroup 6 0x11ae235869b0a2d18a62598628917f1dd45e147798ee21de45df45938b263892457c92d16c5226e2658c0289c73ab40c4424589963012121c0f11c59059e08f84e302ce0914121942491170ebc6d448819d1a348a0b7c3b902dd20f695785fb227d20968e98853108e4dea065c3af232e229c45490f302da032c0b5481b875e204e2d6874c820b033402e8104901b0d7c7f3480b80f204c2363c62f28ca1b1a32cc659003d01ce00f8073294d1e6e8e9827d1cc51bce2e686f28f330ef43b886fe8efb25944298a648d331a640e2476586be265209bc3bd21e643b498e933701920464a358ee3026d0dc62ea8370807703e40a28177007620f23a8c12122f91d3e1a588248ddb047c194959e8dd723d435286b70e8a095422f46e9842644ea36fc747117d1b360b590f3114e37c22c3c3c90d6e1b34142835f0c061cfc2c346cd8c0a1bb448941bb8d4a1adc0dd431b86622caa131c37b04c60c6a308c8a70af654ba1e7c32b22360f3a106c3310de904de1e286de809318cc02440e184624e42050c61123a5008610681370f322522003c5d507060ec43e9802125da22a436789610baa0e0c2d583b1004255fc48f8881114e028407090f3000e05b2249c36f09251a1634281a304051a8e26293f28d2f034440945818792245c2c0944710021bac492418787221ce4a1c9378830b06140c3889a8ce71b3c3e3451389e2144a305c5cb28b117d6401880125d21964a5d87a50a86521a1d9c39f0765179619e860a868b18dc39f810d0cee1a7c3558e69068a0a6491a81c50bde18ea0dcc1b91185167674d87e68b3306ec4614569aa061422290c74702190ffe1ff842e8a1f1b9428744038bea100a173c5a905cd13ae2d580a51b0e4ee424a42e185420b82087c10f0365133631b862f073216c43ec83c10512082c52a800113fe1c84493880d2a110ffe33983fe896f2034057446d84160f144c843ff8cb649cc1374357a1323e5c24890a285cf09e41d6888a859b1ccc19682cc8457052c1d089d484330e6c3cd41a98d561acc2df869f074a052c3ed83c7041a1674173418f824205de3b28d96811f1b346cb403b8aea4412014c03b005200242ee835680770024045808f03522ecc6eb90f3121a11b2014c08f032a00242ee8177011608640148133024205ec0c789d909d640fa014c219001205dc04781950352177425b85bf01161f6c9e18133024215ac2b791a50a0e149421c81591fca40d4295803b07fe406445e88190052094481640298a56141c31783a50296363410b956512aa08c434b80290d85086682880090116023c0d48133024208ac10c8bb30642198210cc22b127a0c8ca0b859f1a7d05de0bb8218896f06a404780090b0612dc09084cd19623324268c5990aea505a266c98319aa0c8c68344b799ca331c681811f0b920dfc48f4177811e002409981a90bba133425b85c3024205dca7681111fca1df426844b7899a33946268cc713e612dca768d28899b14842e184cd0ad217c455e8c40899b32c42668c368ad303e46208323189d14866268cc70607172455e422b99622cdc6654219811e06a40048c51043256344878847282e179210ccd3719ca31342b48cc6841b1a7c1fe85fb0ea1023e828808f066641540a58195073a416410c825d0606096c106822b0c1d097619987892826495412e869b08d50c0e0d4819520aa023c199881b08da0c0c48690f30f7e0ee41ce8a0f19420fcc62e430380262364395830288db1484ac64303921a243c87990f90f7e0d241dc89f90fce328210cc08f20aa0e74032408fa0a2086482a81950bba023c4ec84eb0606206c2f3890d21e6065409087bf207e0ee423694ed097a3272181c19520aa0864047881b20aa06544ec85e7121a43cc2ee84eb00120484140903f08da1eac181880a88db206c6cd80c90b7e06549e1862f03520e9400485dd234a05645c2846d076f55949a28130811f16740474219a0aa06a400482190d460edc37480090352415410c83b70d46563448690f3035255e45e343b78d4634dc6818cc71a66167c1d7834d115e23bc1db46a381161484ac6890f21f20e5c687828106921fa41f78ca0843306540d48009119e086435186e98b3e54c44c18cca8d47563448690f30d461e242c286e88d471d3c35188a32af232da10ccd371a06331c2cf8385075e17241958218919f41540ca881b19be1484ac6890f21f224348798d9b01920f6446749498f2604323c2c77d186e03f4625477d81f203ec66247518dca117a25bc4b71a051d3eabc8d088dd355e41408c8a8d4755e468343d985221ba43a743b787b23482163c3b929f506560d48bf7032a0b1c1db881a8b434bb41fdc6cf17d50ede0d48cf91a0a04842d0917c858f0edc0d4800907f61a8c0d482c70b36414c4fb94ed19c51a8e2e38ce51cda475469a90f329da24343368d2887f70edc0ca881b03520fec16387510d461df44b588590c111a8e0d493a32452327a1fdc2c724520feca768d3a876f06a40ca80090d46167c69e8d37024245f43678d24832b06a40ca90551292167c6a1897928da35040048d390aea04842cc83b719d516661da87750fa90ede1d28d3904b633344c180651a1506561db89490b3615d42cc9055035200244be92c128da33140ca81210c120ef43ea90f30ef2229c67188850f0a34024bed055076e) (ReplayFast.packedGroup 6 0xcbc2c2c0f12a3108ce3e78901011616142cf82812b1a08cc5b047cf8b0a0f64338893e8f2719c4612458587b2202461345778fca510a181c30316b915be5ac893518490f661e19055072e290c01288bf13ea022c2b7856b175625f4090859f0aee0f622b7c8bf052200a42c2876b13ea17743e7879308d615ba45fc56b117e004c4bc91d912fb2eac59b8b9692f3022c4aac949175522fe82a83c3117e47642ed88010ed61f3e2e489550f9e0be45df495585f22f0245fc397117e022a4a4c59f050122fe45f8b9111462e4a45fc12105020ee42ba859f0faa30ac3ba80651781208e19588228f13195c18b4623917e30b22e1c6231725144e2898b6f02122db2289c5c30a2604244c38bb4850b0e5c48083c30fb653d419d92550f1229f4a6a941908660a140ff806b0261144e2898b8890132de45c98a8f180511b6404846c927f2e446128b77151e300249ecb7f06462e42050c0a117210a2e145913892570d7cac04285862a0c5c1af81c705091a5e34b916b02dd15f63728718897315f425c49278b8619b42cd873524b652fa065c27d01952496197893e84bb0e4c12e446d87422492201c6b108050ae634682b8868b169c8d94229805608a2156c6b3068909a61cc8fbc829b05342364181855e0602004c2af001103b607682ac84bf0eb412f40b384d202ca35fc6bf022124960a58a2c922716944f348d3829a264a0dbc1b70ff91c863ee872090f31ac4a9e485b81e24a8a09bc28f026d1b762259244813f3014614809f185d09161228c288a1b09e447244c78b3e0ee406884c70a19101e20386dd144d1d5e5c384cb171d192e4f18b9e8b2b414c5b2445188a2192a2c9c5950b251c9e00084a68e2716fc34f83fc8da702c40b1462990c22efa2facd4f180117860bf8bae8b6b1464253414f829e21e20d5c1ab17d9072e1e281cb136907360e689b48b170cfc81545778192089a1c6c38d2b3d15ae2ee817b055e07440c044e18fd6234a0d2c1a51f29094e3ae825288d7138427b8102881f40fca8290a2861b179c60584cb17f108263b5942c81d30dbc074415782ae300a0e8c3930411060600490510026177401481d114be0a042cf859b081e0efc0c0830d0d0218a2207c121050200a40e88a5f0a6204cc2cf80db0c463eca186c3930fb60ae418641d187260ee409082810aea1f543b5840f077e0a8419981810ffe29b40e882d8881f0a042cf840f12162f042688c2a881f14c42ee856a86f340841f0902c830303c41dc85c30a620a0409085750f3e1f5418e876b26ca55dc8cd40098012022a06ecd8706f100268288013001203720abc4c717cd0026009815700121ac4389859f03010eee1ed8b5e83030ee42e494ad0bc60eec0c08a4487770ee4a5680d1149d055e00486b100720ee42e485dd120247642ed91bf139a103c4d685e1077652b41c780d1148e087c5fc40dd8aee11ac06e80db007217740ab855709a613b47ee90d901a2101a0abc1570b6915de2ee81750a5e11ac2e485f50aee166c2c58bf90da6132c3ab45f5877252b40688a45080e3612235c0090bba05d423585bd2652176c48083c30be91786a0b8b6482af167c1dc81570bc252b20abc15707e62db21ddc3b9077643da2dac3b90b92188c0b690f3121a19b46a48d47151e31da207c5b50eba103c8ac810b02e91c4e60183f1185d18a66a383f11a99188e0688c028bc303445ff458b9a8a0fc46a54517a3a6132ca394513951e2fe223bcb67151e2f22186c30d08ed124e5c994ed17110c369468c7b04ba162c18643558736067c07891f6821313c4090859b0b92132c2f08109121a243c1aa90f311e621d43148d9a804b1ac4014401396fa004c82880250026414466d8493004b00a4289859f282e17242cf85e3121a43cc5ca83bd0e264cdc3b58119004a2dfa249c5dd02ea145c2cf87db0726052ca0b849316fd145e014851394be2e4a249c25d0a2d0ae68ec82b88027004c828418183022432009c0290bba05d400984930a261ad463145138d6232a42cf85c9166e321415083330a2624344a9866d2b0e39746514513877e43cc6918cab23b2216c04544938d6a124c4f0890f21f224342e48513077e0a841998d2319ba167c632838f2b0e087c3958e5b194d144e249859f282e2dfa249c6b11725119e1c9833f2471004e014905508ce2e44249892d1b9e38b42e1872701e2178c486890f122243cc87688f311d243e44208dd72b22144c39381211a1e4f6c1a489130e561ebc0098623194d244e88b87e71949144e643851318fd124e4898b951cda124c1df82a10666348c48689e11725244e489810b124a022c268849313d21cac493859f1725249e2e485e31a1e243c1a490f90fce2e4a268c12109a12496489846b0aae124c2698917a8e61cda489c5c90e4e505c2f18493121a43cc235808b0f7e0d245c985c907e6087c630446b82961f6c2358a188e4f167c2cd8ca48927321c1f98c5a88cf17740ba890b0b92119c3368b8888cf1774233814b0fb2243487987370e4e166c6538c7f0666124c28b47278bba119c19f890d0e4e0ef45ca49098f3a071c3ff4727a95a1c9c1df82a11a462912233c5bb08ce15aa393cb9112562dfa156c727055923d63988c3a8fd724243f548ef83f62b34a8348d39eb23d9c09e8f4c919f234c8da469b867e0b720d3c1a72a85))) (q (ReplayFast.packedGroup 6 0xe84105814b101e0a1ca4284db04aa48bc0d18627146d0c36a42913111ed0c0e2fc84da83031abc000818085e7082ca5142c9865e00ea148c5d30d2d0a2e07d85a709e2173c24642858dfe08e43d795188503189c47b427b8fba1f7c00f425f94a62faa10fc21f04ad09662d8840084af0f249cd421f91fa5122082c10502d507661d783830f3506561d081d9016a08f20c9c005171a308c3fc8bfc82af18545c9411b8b4a1d32086c771077a50aa056c3b10bed01762df814b1aaa51d4048805c813f0014610405d8e3e0432012c7790c45004e9d39572801300146048bcb181e009c6084005a0aa01742ee85c902f615ac0028013175a0ef400481950d6a2d8c1e08397004a0a445d582850b3e0e3c045809f17420fac05682f3172d027e009856b001200140ca86b516c600945d5838f0b3e0a441cb821f282e2ea4a098b9680bb01742cf80130ad600145d68157174d01762ee8f3300ba004c2b58005032a00245cc8bad17560e5ca768ba9245239b40458b97015a192c623405d80ba004c2b58ba71742166c0ab405d802615ac0028bac80534d8c5fc401399f2027c004805d20a2046c0148013072e0f04521859f282e2efa08dd05100ba00940048005032a1ad45bc838705220f0401487d3077a027c5e08321053e1cdc08f885310aa45f440888990d96081446d82f6818343cc30440ada1da43cc2de931d266e50ec51480c902321b2c3b592f9126e030450a86d2813f002482893a30051017601480ad013e4144014805d29da309c44d88731805017612b9051005215ac00280090bba0964045827b09da134c2f3890d21e643b498e93370e6e50ec514805d023649d4322876d04be1b3c06686d5137e309c5ba8193009241b213dc557013d097e9d18bb484b300a45459051001248a49d18bbe813f027c82883972796002212bd051005200140ca892d0d7a1e3c5458bc0813f00a404f8c25181a166c2fa409fa0a200a42e3809f0cda0c3204fc90d21da027c2cd8c0b280e2fe204fc90d21da4efc12b809f1779095e9d18008848b1b5c18b4207a4522f4a014c029001241441488397040e167c3f0856b000a0964a09863c805300a4103859f000a18f2014d051040e1f84014859f000a56343c7890f0c922dea103c207000a00946174207800a09141038005122e2f0a103c00517ae30bc00483a507dd060610583c5101e062c10583c5101e287414541579a9e2e7a04fcd4f176900a6002809f125a2dea009c59f0b8e095a004c0290012004c0028b93015a2e52004c0290302055c004892d07721724140856506061f4c1f8827b16da2e7c1c3820704be178ca0b8bc9121a2ed419d82c8860700146178c05098e2fa2140c25907e230046018671173d0966002879082af096401481810aca0c0c14088670b3e055a181c005129230ba12cc56b005200144aa87e5185e48a46154181805209640c0830300262e244448b9286070fc44dc4259800a30446178181134a2eb2014c0290d6215ac12c42c9877e220212cc00504b22e545c78b870eae21ca12cc2c907e22e7c164830304b109ee2cf8c0284b30fc45ff892d07e21f4c1dc85c91b4e1b444b2896912d625b48be887f10b222c408c8b6d1e32221413d8207296a2ed44eb8259053a0efc0d8833906210c0e16483f117fe1b443a842c9800a30a4002851718090a164f78baa84e3324c4d841698a0a11f2067c11d019e05a2119c27d11c9032e40d80ca844f039c089410984fe2dba01cc1210115001682880050212082c14483c30ad600e4164905480730f64113864b0212179c487890d21e600143ed803901162eac4be8d9b26e203241388b488213089c00283d90bba042411984bd02e9042682a82850cf2022c002856b044e0f645d38b9f175200a408484d117421bac5cb4285844e0f64119c56b0c962d8c2e4941b1755089e014822720aa19e404580050b0e08cc1428c01099604242f38c0d121a1bac8798737177d0a1611982af0052089c82a86790116048435e8049000a161c19784d1051a2944099868716ca40641bc84cb043a40fc2528f8e846700a411390550cf2022c002858707b2309449384d118161bac5de422787e629041f9800507b21f6c496883300520a1409083030b3e228ca0b822716b6240c1194303925a0c0c44d8c2b1c5a179c19780f10eb224421f9c00520aa0e5c9e583f30846132c44d86711801108e82a83970b92108c00285e7121a43cc39b83ef1781108e2bb941b16ed0fce1ec8793184d0b2623682c8850b309c4518c2484672efc4518bc0800b0a14009823307b200a42b580050bb6022c32585e7058e2432142c233005216ec00285db0d7a0abc1cc83d90bba0fcca7681750116012414281330846144c5de44238642048c36b902c87e70abc01482330d7a17740ba8049000a176c04580db07b20fcc3ab82330052001406d85db0bba05d404586bd055e01241f985bb27861cac35b86a50f16179c488884102422e445c4893d065e23e422f8147038e10cc03f88c887e7048411980290b764f0c00285db07b20a041dc85750f7e1f5442a90f30ed62104486819d0bce4ba42198423097e232403f831909ce0ad40a142338466004c0c08bab12aa0fcc45742338466290411987cf0072022c3f2c59f0502228c5c847cf805200e4045883317262d7461583b91c5a) (q (ReplayFast.packedGroup 6 0x15d6364811113b615be4dd900c8ad727145e98325177d15963f687210d71155e35b860289ab0cd452543ed8b5a02941f640338722135401940078dea001a019c5d50fa616ac1c886730065144e8208f7b0276402a0b6cd1701a2325202ac055095e475c221816c885311949a042e187360b821bac375134e2a5c21444d58baa545a154c2a92311117e2a3953687db33449f04375934e0dd4224843b1ee50dd67b6844321590d566ab9323048105be06893d702dd0bc61ba886285930cbca8c42c18b9e1b9a107c5d906d2082c10789cf273506663ba83252af243cc9b788a70de105de1cd882882c70ec4763403b807615cc0bb414982c60664045814913062f420a4c199011604842e7816308be05246148171106e2d643b582f9177a1a341648c24829306640458149184e058c1de82c1145e2d62160c17108bd08ee27c85010225066622f855d03322f440b18149184e117c0b8856e8333117c0a48c2702c628342b541498476117c0b982f1011605242ab4167878a24e20a4c3a502c608ec5e8832b075e0dfc22f8355181603f408e8c2913ca1d842898b8f177a1e7c126829f0af6059a08ec0fd0e6a0cac1d7837f0baa4f7c9ee879f115222ac0cc81490ede0474446881d00620b0449286250db90d5622f82f1062b155404542f184762f444c181628477058c22f80271852175411d808b02420bc4a768c25065e1dc40b8803b16b10bc622f86370e56302c22f81710e222d6211dc45f0b3a117c2ab816308be009c6148a69177a15ac1df832f0f560e2422f86370b620e6415785072292567c2fe9475053a046401183390629058e5d38355184a058c6148e6d177a21841f641638b0e1cac1aa8c25174e117c1788b590b6605c41ce8bd10662144c26a8c2713ca1d6c3a38761171e302c5de817f0aca022c42a90f31082229c0a281470fee03c403f8b7502c608dc11d885f2b4a184a26ac38512e2247c26a88a88a270cc41d7845f023e04845de808b0ec21554613952b18150bc62ba82f1023e47645de42f18b0e117c2ec8355184a2e9c2898bbd06524bfc5e88027237e20dc1788c270e3a2e3c1c8825513461d7460545758b0e1cac1aa8c25174e022c0908513177a0ca43ba817f105e15dc605857517a21d6c47d8c268a27144c5d34587974e161c2bb8bd08b0f117c5d38517184e0ebc1aa8c2508be0e141988e5f2a5615ac04545178b621e0a1aac355174d0fb65c783f117fd0d561aa855d08bd0d5622f8e69184e0fb45e883850116173c09083550dce2ef21aac3ed17a20cdc1aa43ed87da046422f85770b0e145c614808b02664cdc2f489e90d02214c0b8872b181623a41a28b5887db15dc61483bd0baa117c1f6859b0b3b05c45ac459b88be39a461392a301f6158c60543ed823e04845de83ed0115161e3b581190aee30a41de85d508be39a46138517011604cc37f8c0b02e21a0442d8b588a2f15dc614933710a6211c22f8e69184e05c45ac89470ad50d562898c29266e43cc453885321f223a422f83cd06aa30947348587184e022c28b955916b20e7451a8c0b10c21694414928886ab144c61485d50662247c1c08b7506aa1eea2c3c3cd0542117c7348c270a2e0e14aac8b59146a041c60592890b4a1672289c45f0d1a0f1c61283b3184e15dc5e883850662144c48f457783a22e3c178c45f0bb246fc36583c307260cfc1f1827705262dd41788bfe8ad7155460545658a26475228bd2ff17a2034c5de90530116145c22f885912d64fec2abc55d1849145e78c8bbc8a27174c5ff44ed9cd251b40894451866e0a8445384511151139e1de938e89bb3a243a78942849b047c4cb86110499124e19580fd16550f861df839314850236146847d051a02345c98027051a0f8404684dd172a2e1c0b88b4709ce022c91486091722214c38b849289cf05c45a38027172a501c4b288470aaa1c545c443e185260a345b0408d851a0a4c5b0829305320a3404687e107c220f48e243e1871e2e545c484070b4a1f1a046c277051a0a6414984dd07c2158c0b887e1107a47145c88b95080e2d1c853808d0e0913761468299171d134e8059041090304f4852432180fe17bc5488ade84e712341f78273013e0c841e094ed07e612041c585d5130d12062df84810b82261a190c32314d2022c33c838a84e70fbc246832107860f642e9827309a6337c190c48d07de25cc1f98321053e0e2c2ea82f9112200142ac808a89a7123408f845f09a60e2c39783d889ab15cc9f244d3878612341f783d90ba6134c139c3c105f20c8c3b582730115134e2468321023e2404099866089a3174ca97416d895e11b2019c39127c21fcc75c8953006643cc0c2816b118205b2265c5d302d511ce2398045083107361e2879d0399131e2e781210db500160028928832f00140cb44a5800a33c2246c005177511f60028b8c88db001426a445f800a3072211c005179d100600284dc87e7001460443ef800a2e921f5c00516e50f660028bfc8783001460f438b800a308a1c3c00517c10de63b5825686230ebc3a0408d8f661ec4046430d87220e2c5a4407980f201ac23d41a3855211ea0c0c2870302068ca4282f307420e540b943038bd6165a154c5612711068e14383c50002082ca4286af0316203c1ca885104f61e0415486f902e50606143830307420604181830d078a) (ReplayFast.packedGroup 6 0x834a73823502b246dc511909906ae000a0dbc0b11e660f3473485630aba162426281c480fb0f340b98f33016206c437d83cd053606dc03e820d9e6602c40d89143137a06ec3fd9091078e2ec46aa862f06d616c43ed83cd17ca334c3ba908101160d1c51185510e8e02442128549095106ee7998d550e5626f41e385d9079a08543fe8be50ed6334c44b41b79aaa18bc4de83c70b6217643618691283206dc10a87fd0a864bc20d4c1b1170502c60d88f3301622f940d481bb192a1ac41988c99070a0ebc72f952b0116155464741bb81622f9419881bb070a0eb410641bb97c606a43588be6835302c45f28331036203845f48b83059a06a45cd837f049a222c5d891d9011506a679980b103762d3c0708be902922f941738be71216100c0d48bdd011605fc5d842e79e6602c40d88b83075a2f94198952b05d10b360d88b83075a05240588be5066209e45b486b317ce0e14106d2cd17b506ee0588be503620e0c5c18bd9075a06ec5f382cd05ce2e6c1068b6885d32f7415fc55514c6022a0ddc1b1029205441e686b305ed02c60dd8149000a2f9c0588f32841b09143b38bb08363083479981bb12de06c41d78149135e1d342e485a50aaa2f72106c1bb07923ccc1e68be7137a05ca0ddc0e117d106c60708be907923ccc0d889bd0fb60ebc5b48be7070a06ec1a683d51e222e6c13b897b176106ee115829d1e660f244de8be7075e229c45490f3111a43e43df8d6f01162f64a308e2d01762f9407883310be62f7427e8b9b0e660afa0d8c3c91e6617645a78383036213641d9880118da319c1d785d30dce23545d881bb18d506c65a783831e6625bc0d888a917ce16b45b4814904160ebc1ea8277041a10dc5cd420d929a2ccc5f294610bb906c65a7937117cd04162e983af020a376a070c1b116d22f6c1598b8301c231cc1068b9b10c216da106c2e9041a3cca174c0e117cd091619a82e8836303847998be7036208365068bdd037b260c18a41b181c22f9c1c28217079a17543738bb1048a2e0c1f88bda81c33ccc07081b117b60f2c1f88bb110c22e0a0d8cf33041a03845f283cd03622e6c5ec811d037a2f72106c6b117c606c6106836f0d7a06c45b4436f97ce0e142ea813517062f6c9b1850f12d63cac42c8f191761083610686fb07622f9c5ec8385286a03544af9143224a22c40c083d3064a2ec2106cf3301c22f941e58bb106de08345c1436f9e560dba1e5ce6d17c90dbe2ea83b1078a21840df85f50796229c87990ed27a605ac514836f1e3917d618e832d015a319a2dbc0571761162679987bf0aba3452287cc73221643aa26bc3250762186225ed00d201e1eb480544a9909a41c21e5d49b27be0e0463342ad870e15545f29229011506f65f281bd1cda2ec20decbe5070e06f414f88a7055a4f7c5e242ad853e21145b48b9b178a1354078810b140a2d3a122c2e516d22e6c1228bc4853f43b414f41bd870e06f44b28be5053f564418a41bd870e211c6c38b4f02e22f9414f90f3114e06f45e2429f870e182418a4245976200bc450814b25fe2d3a070c3b101c20dfc19583d3114e43cc3df816c842b35543de8240836319d45ed40e18f5603820c4d46d02e504560b884a881c32e6c7348be480930e141604013a2e6005400b8a10800b1f8437d8049000a17bc0d887e10df60124002863b051e0ab4358856302e61a7c3f086fb009200143598e690fb2052c1d28d550b6e1cfc1e580e102b23b0410a801281c3559407040b9901a0912024c29f0d561a7c0c486b3017206c425e8049022a19dc19e81c70cca07fc2b38178897b0a7c156817286872f2c3888b9885ef2d3c5e28b6917b225dc5c1429f82f60a64a7a41b18fc21bec0d880050e1e53d40bd41b18e16277438781b0838b33ec6888cbb0926344a0d8c70d0e7e1d2c3e486b31cd22b540e288ee82db157404540b18fc217da03ec68d17620c942ae808b0bea01f437d868d176215740458123064a0f340998be7097a162435e91430536407a03ec68d176215740458123064a04cc03e8be7137a12f42c486b109ae05b47d7407d870a1574045868d1762047c19285b302960eac2ec87db0a62222c3df813310aa210444c85f917c6143c344842f01b6040c59581470efe03c403f880106ba4f4424e85970e3e140c3e680b1068601f40d882f7053e2e6a2fcc27712de087c89280bb04160e8450345f78aba022c3468bb1064a2f9c2fac385136d179e1cc80648bc74df4ac444dd86521cc426e87b48b93022c2e48129176117765d885c981160ebc01783850df655e44c190f3114e0f5413b9125228625ec5cd45c78aaa10522e0c5d31a3116fe84f90990876428a1a7c34f011916f61f883d8891f174c1ec434f951e0f62134c5ab11d2211c8da80fb09e20d3c2478874847701d48244193890e151a04ac09506f5059600a85bf0fb21ac434f9345090e056411d8596800b05240bd809f0b7a17541348005091a475442986b307d611f40b283ee800b09a42de85d50fde242c1f9848d23aa21548a786f301161a74002819284d309a419f82728b7b0e2c233827384e605d2108c3c11cda0e2a04bc21128fe025c135913122661a622ddcc590e6a315a2cfc5ff1335167613586e904dd166e4cc94810261161e2488fb9268e10022bdc62503350c861908adf15363dba2bbc67b1449))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c059419da2de0672178c37705e10156221805482df174c0b7431f875e4a8a180c7ef080d03a61b380e8836f0cfc0db42f7888e161a067c5d3019d0a06385828085d318ac23942e78a2e012216ac3b300910b36734804884c70f1413142b986fe0f3a059c3c9016503a654980e8826f175409b427b84f60c02156c35d27e90a962ae844e84e71574024425d81f2047c04785730be1028e051859684a715540244235873a05ca10ac6df0aad0176a508b48803b189c2f583a51aaa1f1410a801d08c61954347871300ba118c32a93d1128a45c2117cac727bd08964f8821186560cc45d4416597e60cc45e3401d842a35543e285b10c4e17ac3ec81650ab61a2c33f82110d864e543068695003a165a108c5b11aaa217c38f83a5042216c435383fd045d05966aa87c5042a15b4001873d02e2189c2f585ef044a08d401f81e323d6021c0b28653062e15ac2df41658d1e1acc3898164846b17bc00182150e7a0c82117cec1090d089610a80030e7a17bc0fb8320842b35541d285eb0fb214a428d821181224f42106c1210e5d0816267800283bb153406041c58b6201220d8c63123f906768ad930b04d505ee20f800282eb0094045412d8d5a040c13d94de824f13fc0814117894e499a086c65f018311ec1ba8002813f0fe4001404982f605d4060804906660efc1ce809f011a0f8a04fc09f011604342de838a821b4764024409f82ea03040248333073a052c08683c124520e2c82c8205022e027c307802107b209dc04691ed0291045e08683c102ea48a41c5811707e60304024839d0b4a049c47389531052495c1f541278b4a1f4427881210b9e43cc479889f1b3614dc25983d8822f0304024817502960e7482c820506660a8427e810b04b6396c04c91f7013e1cac0cf819107d60e3c112410d82ea04842e7853101820124199839d029628d41f9810d07160ef499b86ff10a621643b590f912d617a4a00872b022e0f840a44117818205d477a809f009228d41f985a51b4e561c23e812707d5043682c82b904b90126246810d011623fc024410d891a045c09689010846043404f8385091e1b9a024c48d021a027c298812303621dac024812d022e05d4060839d07860d040ce813307c602341ec93770ba101260248422837718d46b741b1891a048c0d883f3222a172c1ec41b182ea14c4096811701820e74085875502f60f0c1a0813309c20b7c0f383e282b314f42bc853a825b05ec1e0812d022e05643cb88830bb61dac2468175076a043404f80c10296047c26e83f30b7213e4a438461067e094a0acc48d018212940998329067e40b2096c1170786123440085db01161294099831e822f0e2c0bd810d013e123408b83c1025a0fcc2d28f1910a643e40ac891507d5056606081170782049c2de847c825b1564829808a822f39b4246410d891a04340ba80c11dea0842086c175091a030477a83c102f6242c33c83f302fe022a060c0c102f504162e7810c81830f641f780c107820cbc082808d047e034406d867c820b09cc19c817504e60efc6c140c181820a4c0968272818303041398175072e0faca09834f029103060ba878704e502c639890148007000c05880c1022e0564a76810482b303040588159020b04144ef41a9a4520c520acc117070e009c1568be8822f045c0608b9a822f02c40828b4f26f62f9a060c0c1070e045c0138be9077a17541c385b125822f9431b8747016204145a78bdd01f61c540a987990f4e2ec40ac86bd0aae2424637415994da04141498886822f03040828b4f01622f9c4a38bdc81830564060833305420e4c0588105169e443407889e9250e1d24069838717d2176408b40c1820a2d3c05880c101e244340acc90b17cd03065d883b5070e03040d4808b1bae21644b5856317d24f8c5f240c1870e158c2aa883707264a143a482a50d3502c60608b9b070e05640138be9070e05642d892c117ca211c058415997ce21148798159011654740d880c1197a074464641b1908a43cc0458dd717620304427895f020a2d3c0d88b9b120a23645b441b1908a43cc8e98c911416366a0acc3870aaa2f740828b4f17ce05648788be482b30e1c42290f302b206c20dbc293033e56520d8c08b0aba0e1a08ac1dd0ffd030642290f3070e0454060808b02b3375c3048bb10d1a2fa2060c115070e21244208be5036205640138be90182211487690f30c12346ca038d148363213c4af810522462d3a0acc105169e3474090822e822b04145a78849111e04545d8815917ca0b541c3872b0e6618dc5f34159920204540ac8bb0822b0e1c2ae82af020a06a40888387022a2f9419783391fe506a62aa838681830e1c0608555011606a41c3884521e606c45f2868d0c122fa20d8c105169e4dfc0d840c1836e15b40db81a9070e1a345f4808b018221120dbc3870aba04145a781b1109e257c8918be4836306a42f38be683532ec41c38845112a056441b876b1491056642290f31e3217048ea40b19cda02c2082c00302e20e1a070c1450af247a441f400380062f12058c3e9176101f61d78813114e22a48798104800703845f480031e6617dc05881b122862f9419883d7114e43cc0d491d317b5000e0d483ad016206c48a186fb1e660f3403e8217074602fc35e93f517624bf42f781bb0d96438c19288a7115a43cc4998707036e) (q (ReplayFast.packedGroup 6 0x22c0b88b510aaa51445f6443d8baa0ef4024812113fa05c45a84425978e059419582cd17390f7e5a882c187be2fd41c284250582022a212c3df17ea0eac1e682e500920a945f9856b080b54ac2aa8bec87bf01244de83c9170a0c940458403029209f41ae83de864b0c94abc85cf21e6229c3fb8b6b0d66052413e898486c326cc128c04912de05c40138b5108ce0d82104c3af0d99010684f80411eea050402490030bde46dc26e90c68083427c0209003027a40ec03591eb25a2010c0228f9b20d642cc312825110ca461c02482090bde141c86384910809010602092e3236e142400a806d21663f6495e90791f36012421285ef219a431c0fa81ef0922421c01a906a884b01241cb8a6e841301242f790c7072e43340f781e304122fb41d98bf8841301242f790c7072e433484f809f041205c45a880fb20060c2e9aa92e284132f1c0b2832506561f043e28bb315d22e72082c32f0e6608240828bd6841320b45e580490ac201244b78b8102420c8ca8e8bc9175e21540bd88c3229e1dac0ac4023842a2d9c104808b16ee0124011952506162dbc198842516f60ec42264425a3b22d9443688a721e61092185cb77042a2d9c0118b792a4a082404593cd12be22c41988e890ed60c2c4918b7a861701248ec939b16ca0ea44e94023842a008c0b9422f88964f7a011c0490412022c2aa8b77042a2d9c0248331074a08240458023045e2dec20189e502924a242ad82ac845f01242ad8b6f066235541d288771cda2d9411781490d622dac04f88a4845f1bd44308b6080472dbc6aa821500920e942d88b670412022c5bb8b6328ea17f40118d550e560e94024855b045e2dec201886913ca4aba117c331045e0d3c08e4215809205c40248209011610f45bc8b77097608542aa8510842b0e64024830b07c60a640a48277004e2dec7368b65077a1754484821516d624bc5b64511968a2dbc07d8b6302220cbc7f944bb809210f45bc8b77004e2dec736833916c910f625d8b6f16ee01240b8843c89770824222c253011510968ea85d316d90c2e1df8b65078639b45bd420996ee10945b3820916de11140248171004e2d140588b7884132ddc2128b67009208245b185870a220524298812100a320dc1e185d90bde15841a780512082045631384ba80a30e4c099860125964c041858a6d022a47ac02880c08b0f2ddc9148b7a8a232ddc2128b6704122d8c14c8a6d0a2216545bd451180920a645368531238a25bc2b0932316c22db406d817b024204cc677442596ee10945318b78884b10945b18b7700920e7c2888b650ec22dec29bd40d12d62164abc451183322dda212c37f1cbe2dda104c32f0a2201241048b79004e04145bd4209865e1444024842516f605c441b820916891096197942f08491446024872b0e6618dc5bc44f1976a03445bf40a597ea2d740528b7889c725bc02443d994c6300a1b1c32506622ed43468c0086c32fac5ce8b85104a2fd21aecbeb01a22e120b7c11f02dd09a6852909906de427a11cd4190d89054e08985df054e138a0a1c5a701f613c42e68121077a18249c786ff0472214c42a8777108e23a4420914f02a614440a1853704d2188401b837507b2205439d407580ea0302051c09f2491025604a80a28027004c303842e85870d8c1b0835d03fa0b0c10044a5894a42e22bcc9bb0ad642a2202c03d080915ce2468a0e88db193423645578bde0122213c067084d14f65e98b9104fa052229dc09f21710ab62ec834f07ae22ac40e87b70f721dac39582ad100114869ae80808a3742e47bc83cb21ad145e28d8517075a0e5c7b2451ba12a3d8c1e590a08a2f3d841ab90968a1f3d9c84c83ad214513fe81e83ad206510e6198843889cb0e0caa344dd89ba0dac1c38f6e89bb3dd41d690b289b34c8c9ea8804899f16ec61f4095812a165a264c3350d910ff61fe88008987115c2e38434822b0ccc1c982a12aa20a6489b8114898307bc16f44b3869e1eda254d0a1212a0dbc84d44a59ef20dd4863427184160e6c7058270891f082c1e288a1098512361ae92d2890f1394024447d8a420b9a23dc5990dc2006a23bc7190d6a4c8ca9e80c088e701ec06043ef81024c141f7446d80220bd445d4461a41a0faa229c15b26a9113e0058418889b0f4c225c29f114d11262e582d6888f05c4024444596ee2dbc3cc8b7a888717543f844418c0255b4425443da20e2d12212c17116890a5e1a08297131a0d9c43e8395009205c42b185ef087a1c640db8743084a3a4a21fc435018110f63e287c10cee0b749a9818d2ac6395210ac2150f2a155a21dc205069e1c2221cc381111510de2b18048884717ac024441f8e3a19621a1c049083e022c211841f0116101c28383a5073e0d0c5a6442389e21d844178bae883f01248ec8baf13662d3420189bd02920f2408f8b81083e2f1c1488bc8883f01244de83c91702100c0a486bd08ed101e39587350e622e641738bd48803189c89b43fd8c2e200a1fcc37706de42da040c43901010fce21c866a87df10e433743eb887211b21f0c43908010f6621c91f0879f10e4911400388a6000a1e5c44b00050f0626480028767130400143ad8892000a1cbc44700050e2e2228002870f110c00143778882000a1bac43f00050dbe21e800286d710ec0014357889a000a1a7c66900050c861bf88228167) (ReplayFast.packedGroup 6 0x27602480510ac240fc1d98467173d02560338049000601446168bbf238a25bc3658b91180211fc04a8561076605ba04ac003180220c4606406780ce000c2ea8049012a2efc3f89053062a303204ac0491cda441c9148315176d019e019814905320124001815114da0ef403381a90ae9019e024829914da000c02885ab17524e3c045855528a23032019c03300a1000e02485630006012402885ab013a019c5db8b97071203fc0aa8187108a2f04879802717861824139808a80cf0274024868d012a05243d580510b56019c3f086370e5609cc04580a51822139c5d040a582861c445d6406780921a343d580a500ce05b2052cc11181e00ce1de803280cf019c1de80330285027602487ab00a20e4c1a082cd013a1a34a098273011602946078143185d02961df839301a60e4413b82a10b5630444a3884f12be1f9c395940105b6064479d822904422dea04ec2cd00062edc46e8bc0812b000c0248005053210dc04a898d14da0ea45db8bc1098e05b204ac437000a000c0a8805113b6002404a8bb7172e2f0404f87390a2a23c4427937a812b10dc024829902a2276c02885ab28260df40aa884910820f9c19d8009000a54f4363855d0bde022c34487cd2b3a030403f94ae8013159c02440038092158c0018009012a00140a88c11181e0ed408f8f190baa4a8c42989db108e0a5c0d540958092158c0a48009000601442d58c11076a00cc6078f19059a214c9f78ba080cf2eb40c38c2e801303ec00482cd06820e4c283800305ca01240a8805103a2019c14b8a4301860d9c2b385e3013e02547c38a4d0886029204ad3550d120a6497180a707ea459c7c991de80cf000c00482cd03a202541a083930a0e0544028814900ce06dc149819f0ea6043c80d4095972a110c5c9406780ce317c2218b7880cf317c5bd400982a2141c08881cf009201442b385072a7a027c7fe4003854a022c1da800300a216ac9c787bf10a6211c6c38a4116c5000e152808b009220dc3b587ef079a01442b1800300120ed437f4003878601244c6829902920d041c982a5011620dc3b587ab07221f4409182af076a173c6eb84c72546214c42b885501e203dc079884721f225844658899229e1644a10809d0e560b7414e936f05fa050429c815909e6019c09c864f102e0a44463893b079e128497d82050005014602885d317d501460248095178e03145fb802717ea111c5a880510d1a2ecc3f8856317d901460b88b9d012a2f1c2238b51009203145fb802717ea2fcc8838bed018e2ecc8ec8a6d01160a6409080510291031e0b88b9d009202545e380c517ee111c5a8802717ea2fcc8838bed04a2047c0a4855500a103160b88b9d018a2fcc1668bf5018e2ecc04a8bc7009217542238b5120a6022c2aa87f117d903160628bf5018e39b45d940c782e22e7404a8bc7088e034c5a840c582e22e7404a8bc7088e2d444858bed1cda2ecc53683e9108e1c541498b6a812b0f340b88b9d01962fd41668165018e02545a88171173a032c5fa82cd17e60e0c024949b114e22a414f88470189032e063809516a2032c26b8bb28197032c5f980c7012a2d441c183af02e22e7422883d504ee04a49b8812b0efa2e12094c09516a20e0c1d780c701962fcc0b88b9d08a20f5413b83372a6a0ac42b840cb818e0f343d58165045d031e04a8b5102e22e740248bf7018e0f1c16a8bf5019605244b78b8505a62faa065cbf7018e05c45ce83c705aa2fd404a8b51103609145b540c797ee02545a88171173a2ecc1b08149018e2fcc19388ed0116032c5fa82d507922e140ec8bea81970ebc2028048818f02545a88361029205c45ce899d00920b341528bf50116206c2e7812916d6032c476831f170a0c740788e9f043d0256024809517e6031c5fb868d05822eca063c171173a02545f982cd17ea0e1402b8bb305420cdc06390f31a464c741e2835c818f05c45ce809517e60b345fa838500ae2ecc51a8bed0b4a0cdc15083af079a229c4a983d50fce1cac4308d932a9d02560b88b9d02960cc404a8bf71cda2ecc1178bf50fb2031c453949b07022dac35988a102921bd45c240c782e22e74198809517ee08bc5fa87d91cda2ecc1509229011617541ce814b21e643b499b931d281650ec08c80c90ed61b2c36f82bf029e157c0e58213039a059c16880c71db50afe04a8bf721e60d7498e422f875e0124a95897108962fb204ac171173a0124198839d0b66052c1d787db0bb20b045d982a1078e1d845fa8a632a56022c5f684f9012905c60b88bc7064a01241bc8b51065a2fb41178bf705822ecc1e389bd057e2fd2196c32502e20de45a88bc7065a0dfc249808b07be2fdc2ea92ed07f604721efc2c123b22eca1bcc9b302e30c94024817116a203e41bc8bf5004e2fdc1de82c901161554024817116a20de45fa802717ee0c941ef8149077a18dc39580f90f560abc5f68a7f0b4e4de4266842d24110f7e024832502e22d441bc8bf5073209740328bb286f324d4192c3df17ea2fcc19294ed17da01240138bf702e22d440a1816c864b2fcc1ef8bf5000a05245e3837f084a0c945fb85d50b410c965e383df17ea10945f980490d1a0a945d9808b064a4e841bc8b8487bf2fcc024843d17ee1a341528bb30116173c46f8b5107be05c45e3443d809210f45e38a0d037a2fb221ec049087a))) (q (ReplayFast.packedGroup 6 0x5be0d1804882db095c024416b899a01220b3c24100910596371804882b31d84024415593ca01220a9c403009105369cd80488283154402441398d1a0122077c837009103b631b804881cb4f4402440d39186012205fc0bf0091009e01380488177471402440b589be0122059c5d7009102be2b080488137156c02440978bb20122049c5ed009101c62d9804880c716bc024404b895a191c07b40258b6a4ffa00cc5970a46089a009c049002616cc0d081bf038200644b786b5004a175c02582b710f618343ee80630aaa234c089406380921f7430685d70d6a0e842d993d111a602d2025c049004a00643598013038206841d085550aba018c3649481016a044c9e840258092006435a8013074200944c581d703aa17bc1548138804b004c00c8025037e04cc0e083a1016a1acc0e082870416018c28182ab28e2012c077826703c652c438c406383860632025c50305561ca407785290d921a243e494e2804b012435a896f0386070414381bf03420e84105814b0f461ea43ee872506f6099c515808714b2050200cc0490032157402480190026070414381a1004a158c2b3807b010e1a1420c8557014d009600980190742077c0e981e1135202ec02481530ace17bc23940198026070c0e081bf0342111c1d0820b0296160c1a380630032012c2c6858f06f609944b1850101d6140c3d4802480970124223828700c6004c0df8347038607040d0804b0f46285c22c85550ab6106409580ae809701241a385830742012c099916327a238b402485550ab647ac2a685ef271a04ac060404b809200942eb85530ab6021c31640198092018c00981bf088e0d1c2c181c303820a1c1d0820b0b66052c1b3837301da0c240258a09003202d404b80930605012e02481a107424f4405a82ab0f4200942aa85ef0ab6012c043812b0a2d0096012808a80c7012400981bf0742052c4ea80ed00c64f44a2480490bb21f6c0b040638092018c0a583a113aa0f242ec89e50fb6004c0e08287037e082c5049431016a0bcc8d740638092052c1d089d50bb2004c0df80b31c5a50c48d7403f975a260c5eb4013809217bc009402b937642a2009c0710056111c1d0820b050e00fc2c18347002638b40318049068e156c07a4013809200ac223803f068e160c00980d30ab6158404586c90266026a069c0490056111c01f83470b060a1c03883a10b66052c06980bb005e17ac28f849b0a1d034e105806394b2143a01fc28700e200fc0a680490416034c2b3855d0ac60e842d980bb09561afc354858d07fe039403180c0829b012401f80d30ac625142ae8567050e01c400980a7232a10d423b8a12807f0124015855d0266159c2b1828700e205343e584770a263d7c01f947c829b01242ae80f582661382069c0490ace158c3eb40718092004c015844700e2159c2ad8561011604cc1a385830d92026e4dd8121205101c602482870342004c01584470742082c10b8509010e47ac137826b00de01c47168a59050217bc06983470f861f240f587ab0aba0c6404580f5029a00f404d82bb10ba0dac37b903920ee0044865414da06642f429990ac81eb03d40a68377024240ba0a6c121206103d61cb836f024240da069c0490bde38b4269804101730ddc20740af8b0609a2038c04907920d9c00b81a10056111c08980f50ac6155428e85290b060d1c3d1872904d2189c0c591e4807f1c0c0a440138056111c35e8013068e01c40578049007e0e840a585550ab6021c00b894527a2007410d40af8092111c1a38583074227940574071809200ac2238013068e1af40a5801d00e102be04581330f4600960128121205501c61438200802701c4009804904b2196ca36842b034212dc0694013809201c412c86050d7a51b43ec85b3029615742f5801280e3012435e946d0e7a4fdc35983a10b661b5c2b387c509d2030401f8087002e251410d93d08057012410583c500561af40aa946d04b21cf4038803f2a0609d4328865b0bde0302038c04902aa00ac12c878d28da05341e283a1041616cc27680af27a208dc135807101710556024802b029a0f140a5820b074216cc0d084db02aa1594024814d0342136ca4286bd050e0e844f286b30296082c1e2880f04a60674831831702ce05640b241678ca2217a0acc04900d2056451b4165809206540f681eb02b317bc02480c10346499a0aac04900e24e942aa80ae805700ac7168180818f031c02841538092158c2b3953c828709b411d826a805706840154141809217bc3e08567087d00ae01581410092052c1e283a103021aec2b1815282830cf4015c0490296082c1e283a1101e0604a4281a109b60a1c35a80bb0d76095411e82830056123c2b085550ad217bc98880a68273456c060412b8c4e1a3a094c67b0af9048e47183f2821f0dac1c3837721323d9c852926f252e130207fc7190862030200cc1a10382006207bc461079d0376318897e81a70a1c96a40cb8046037402840c7840a0522062c4010f121a3a053c4dd094902969f0895321e61fcc07d8bb7013b0ed408f816b0ba62fe204ac067012a02741c88003014a2f0c3768c10814b01244b780db009225bc1c8846702a2276c4dd86c902223eac052825d09e102965cb86ed17410276024800300a216ac2ab8555011604cc090808f013a022c0908bc3175a05d43d183290b15) (q (ReplayFast.packedGroup 6 0x3012041c083010a3f441ba8fd6810b0e1c1d68fce81073d0c7a0836b1e7d01862a28130809b500c011402b8e6a1ccc6a34021810a013200dc0390382008404d802b068e018404b801b0e1e00040d586ab032a034c271823102bd018601081c10072121c04d802b068e1a2c04b81ab09c6036c00d870f01a60c1431981fd06321ab4183876b0c5e1aac0ca808b015e26ec0118051020a092c0308fc90386291c39685c280c308740908f8c805700ac3878167012e006c01081c1015e00e4978817300c21b242bc40619aaa51d415e402b8d1600840e080af09c6121c38c80db005607ec47782010a561ad40ca80dd0106026c099904900c2022a015c09b0d16121c0948719004202bc271802b22ce3e9c4a280f4805700840e08097015e00e40d586ab0c5e089401540218136070404b80af09c600e404580210d5a1ad435881ab0ad6008c0868c0101422f4a086c21b2a3a43cc45387f704bd00860498021090e0a54094818d0002067c1cd809b0382025c01c810d04d2447404892c70e3e54ea086c09706d20bc4391814c8043026c04584e30d1602bc01c810d004249e4a6c81e702ce034c0a6870f24820ea4a9d831d0b09079e086802129b202bc01c92792a2a026c0e087a5066a0a8411a82da8043026c04584e301b61a2c0e080af090e071423e82d500420e7c17381730dca04a41b3813308ea059c32f80c103e20b640ad80618072121c37d856b02420182086c68b013600e4243863303220a2c23e86e50252059c0f3810c8517025c0d5951529b248fc3d2816684cf129c20d41c188ce111c05789db015e111c088803901de009c0e0856e80c3408c7c59027204a01847d7425f8bc22f2a0afc7db066a057c17f424b8b52168c60741a9aa563042004d0d121ba0e1c7c040058012000c002817996a605e4359839904be2114879933700ca4d5a0bcc067180500160048b5300a217540018bc902f230040028c0310de259442988a92876502c99b931d23ea1394365876b05de092c13b8bb50bca2e1a0bccb5305062f22004c4bf02960024223809b04a600e40288bf9013e012405b801d04ce05e41354049877a2f246018c01070a0cc4a95949b17f206a44534009888e2f2404580092af221644b5940d1801002600180050116182442990f900a235bc60140038092000c063828b180a009c00480af013605cc6008bf901160e940bf815917690a2e02480510006031c3e983bd05222d4c2d5809b01160a2c9c78bf912162e7a148c04900a2000c0638281077a17543e987bf2452214c60088e9059a51b46aa8b9f17f21cac2d180fd09160b5a141c3b1116e1d04139c08b04a62fe20e5c02702e5012613980508007014413980c7050605246018b530092072c0018c01220e02bc5fc4283829201441398c030092111c0e540498b520e146b783af12be0354458870112e21f1c0248c048503026c0454273898a0522056cbc9015a2db211ec55721ad00e62ab80390f9600241398437047a0a049ff84290a360024139823d086e0a049ff842900721f2c14183ad04d50a0e1418273047a10a401c87cb1ef50a0e0048273047a10dc14093ff085200e43e5839704d50a060048273001645ca11ec23d0aae002401c87cb048108f62ab80390f96002421b823c84eb0eb41cb8f7a84d73dbc1ab90be847b14d412241ff848247f4122401fa932007a0f0c0fb03c100e611e803903fd08f611e8009129d084e81f8397208107fe0048273047a07fc13584290aae084a11ec1ff001208f42ab8039044d09462ab8244847b07fc0048557014e09cc300800923d507fe2ab8251001209cc0ff808b048201148f583dd024208f481d41ff886e4a5c17481ff09c10946139843700120942135c2730012565a01cc2730071089e113903a83ff09cc3008009086e55340ff426584d630b20ffc43726fa07fc3008133061e44043e64245848a099c1b583972199091685c826521ad078612281e084db202c09982a7287d084e10984ff07960d5c818426b96b6019c6154269812e0ff2120c26b048209a41c38f7a84d7435c863838b1ef109a61bb824084b309642544267a17242cc1bb90be84cb0dbc863425984b20dac1cb909c84b3425c1bb909284af246406f42558c56565c8bd800b04a6106211dc7ad047509468b9842f0bf6113a0dbc06f008a06da0edcfef083a07d40ed81f1200a3fb47f882450c9e01148f585091fc63ea499a84af10e223140908426848b09141bb83971fe90916800836b1ff108a611486ee848343341ab8f74847b0ddc820423b8e3611b2097d481133e04ba117c651025508a60b3816d25d1089e81a836b207d0816102853a84430ec4569421f80fe51f41ab8512836f105c0db410597a62f540828b98841f083c10f839706d6432210fd0af06ee42ea0f0c1e12009086e5c08b9317120ebc4a542139eaa3d441cb8f56841f434c1fc90c483d71bf4381908283c33ffc1b78ff683b30ecc02841d584a646b2066c0cd1791074e4e08c2e839b0f040a441cb80a205242628bc883872ea45d08bab17320ebc48941c18c5e455a0dec3b101aa5134601404986c601220dcc2ad009106de2618048835711ec02441a9853e01220d1c1bd0091007600e80488343224c024419d8b3201220cac1b900910646154804883170d540244187841e01220b8c9bd0091) (ReplayFast.packedGroup 6 0x96012808a805b400c09e909e804b048400c40118aae00640088667048200940188f79072e3dbc3338241007200b42b685310a963e0493991711eba4a2c11d8f7e806300641e583572172355c86e80310156436a018c357005a00e42b6853124e608ec83d402d84a610ba012c0110cce090400c85fb004a0f2c1ab90b91ab2087a012c6670482197c331865b005e3de46bf8f7d1eba3e041cb86fd1ede00940928f7e804b17ec30380390a4a1d7c2b68413038a126c2a34011803200447bc8f7b004a00447bd802d1ef200e4095804900623dd2024c41d02be075426e402d80223dec6bf8f79005e00c426e802d1ee900c601c80111ef604ac7bc800505c63d14258870b1ef9009632b86510caa194c7ae8f7d1eea002417a84ad0a66054a008c02521ae004494b947c805b00e4483815f0166049a008c0a71aae4374acb825324e641ec8bd90b90062006409f947d0022143c4a2886b03da0abc8c0857b20d9009601680250072029c0248655075a012c1718fd509621c2c860404b814e00e40028048804b0e1c00c9297009600bc3f5813b1c36400c21181f30049012e7c891ad0016094c09d9195200500b61d6826b005a46dc10f402d875a09ac01c802d2622087a016cf23048200bc0598541094d006600c8557207d006600c9035005a012c315804f20760e1c7ac8039252e47f40f1926f1fca094c80e904502be07dc0f78401205a031480c82df208e0ad448d404f809600b400c825520690096031802509361c9c007800b0822117a025c02d003240d4820835706ee3d64935903a805b006401690348033012c00c83f7097e0eb411392771eb1012e0298f590032118c81d804b2086016c018809b009e12bc7d9808b0e1610cc5608421047e148480e404f809e122402a9019264222e447083ea80ab016c02784890032075c80e864f01ed012e02d804f0912012a029c4790031013e00180190d16015402c4019897e084c00c805908ca0064820903b0c82000c37d80c31b5a3e3a023c0472b0a02f200cc04f0032030a027c4bf0426026c244904107ee3e3c0d080371f720bdc0408485116a22e437e9021106a238482194d5015e0fac80e8183009e014c02f8fb3011202a440380f302a24d547f2405f80d201d2027d049207612bc92e8fb28033410438190210dfa410c37d84bf042608dc027848901360064ab694d5209248f480e903b1f66193c02f80d88033410437d86fd20861c0c8108237009e127425f821300c61224349861d07ee391c725863901761b040d69227208a406401e9321117a206406f819b1fca0abc8988097003102ee25f90410df61bf48218703204208dc02784890d261adc6aa80bb208e18fca6a9359203a3ecc02f80d92076196c114843081b312bc07b40c3897e084c82083f701864d647d9819708ca40ea061c4bf042641047ac8059006212248f1934707c1020638182f680b33d6401883ad07ee12fc04d8003000a1bec0409041018218748ad901d0c8601641f7408188c61c2c81d84ad2085015625f8055036e40d41099111208e01bc96881f703c63e3c8168317203a12441768bb280ab12fc81d822706ee354c820404f8472030a016c0e70812115c238846f08d2102c21180af1c8e392c133846f2082115c81d864101ce1224234903f08e23d6402d80551f66012c821804f1fca00b40918081105623841f087032042098406c41238b1a11bc820845720761904073848908d240fc2388f5900b6012c8218423012602bc04d8e472866141482386070c1a1c7c11490450df6186c3d6812307c1039e2388f59009e3f9401684230126115c81d805b08de41043208469207e02bc04d8e471c96064480c861f06b636f47d990431386165c36c93870492003c20686fb042e2a7c282404f815e013c36c848908ae40ec02d846f20821904234903f015e026c025805520863ecc0278423012600e47238e4b0936129c00c80e72ac60e74151943301b6411c0b6826302e9062e0c58164831b0ca45e14179938e0d120b3c15f287e43420b2c557007200bc2b682510a32108c0b982410296011408b415b82b620ea0afc08b02f600120a9d29b2506109a0a6c36b095a12bc7e9410fa146043c84f414594da4982094c01302e504465238771148904362ab83e481eb0a6419f897505320e4c1f1836703664a1c0f7923f07c9037612991d924c210548f581dc817718bc20f40a1880208bc0b340498caa04aa01dc4cf0ec623d461e402b828a0d444214005800a301401d804901421eac2ab81c1017603bc013856d139a355c31884670c4e0374364802b041d03762ab8049007602843d581c10ada02ec4e6863101de355c22384670c4e044466781e1187100ee02480dd08ce2e7c02480dd01de1dac1298447015e059404580a1065e043407a803b0646310a086c0970aae06ac19c86270c62096207ac12119d901260028c0502e62f2407a82530116028402483d8820b3d147ee8fcd1fb20ddc0fb8fde81eb05cc05087ab01ba006c271856d02a647644f6808481bb001460240498d6602842718153170e2f245b6808b04f210e2002c049000a02841418bc902f21ac46019107245209ca024cb53000b111c05085570fde1eac02486b124520014028808b04a6026c5fc873d0a75034e197818e814300e4600408597f2252c60140498092)))) (q (q (ReplayFast.packedGroup 6 0x59c0888082802b022c06180188017005c0058253001e005403d808906720efc1368fb6802b002c1298089002e002c129815f06720102005c00d002e111c0058c0f16aa019c04a80c318210036006867b08fa005c00783992776002c05586b1004e111c01c805116aa30346088bb7174216ac03483bd29290036007801701ba039c3588557003a51a40068015241e021c060401d801e005c00080ab012e071407387d90a8e094200bc173009200bc08b400f801e0a640b9802f003a0122007c29902e61ac4024400b8aae00c4005800f002e07d4053401780761ad401c80310cf6002c01a8093002e0014011849d0e16121400785570022029c036806b03de035c016805f043a3e6a00bc423002d00ee00281d90016155c29d8050806b141c04b400f8a0e048a005c011023a141c01891ad2a9a1a842bb81730016003c01c80e701fe04c42a786c9025d00c628380350a6a001408e8507006a0c2c01881d9024e00d40188507007607143ec809704a24c6c03781250c0a021c77c800d032500ee01d80350a0e00e42ab952d2636091201dc03101f603f408e8035124200140ec8507061600e42ab805d052a1acc54487850076027c85b405d8a0e155c002803103b2047401a89210616250402e82e701ea05ca018c11d0a0e00d4185825100de021c98d865b0d6200e4a968031039e06940f880dc806300c4093c5572011049695f810c824700442a68096806b141c01a937d024649cc464811d02e500d62ab80348247155c120411d8a0e012408bc6b1003b00746aa862f020b025c008854d0aae07fa07fc299028901561e2805481d70f24138406181d6018200ec14b003903de147846a81e7155c27b40e7815621e206fc55715a903762ab87188187108c00d91d903561a0c1e384d90c620942055c2990aae03b43a285250c5e1a7c2bb80ff015e1c64955825080ab06fc1ce85c5066a0a840a78ed313910126223804900aa01661de83af17ad0156024802f088e138c01c83b900fd012601780390092016402a80dd0156030a06ec039005e155c008856d0a9a03748ec91ad24c2036e8f580a680ab014401c802f088e155c5eb8bcb09c6027c008856d01ba47648d68957000a01547ea40598072012401784470aae037c5eb84e30022001406d80550ada01648ec930681bf00e4024802f0aae037c6158c2f0662138c00880db0b8615b42a68fd91fba0e1c08240df809200bc223838501be039c72f85f30662022c608897123b2229c5db84d10009039e01c802f088e30b427186b500fe0014286802281bf00e44a9895f21e622c43df8971011615ac19891d918590126017844701ce00e406f804900fd037e01c80f31cda03dc5d780df021f060401140f79cda1bec19880f7181e2f0408e8861175503de14783852a56259c0df8bb681e717546068bd31856272c1c280f281cf175401784470072012403f86b50046039c6068bd31856272ca9280f397521b9c31440e7851e17543f78e6d01be5494198896702c606fc034952b1781037e5ea8bcb175e0e3c9e6813712a501fe10d8b90805f00bc4a78010805f094c0af802f1eea013e7dd8010805f094c017804f084601fc0a585570022029c3008519022d03666168b5f06223042068cc2d17ae0cc41d78a63088a030a062c0fb05f5030e61681a9185d02f66e98d6e80570cbc1648121069200aa05dc28d037e15ca05cd403035d02de3978c008167022c8298bbe81570cc461640a980f2491a04bc0390ad9006609081330031022609980248103047c5df40759e0a115478b407180e2052c2cf827a80db422484684ad210d017e834906c80b7008c02d805f071a01a65db87731821017e51d8b5e80b72d6c1c68c0c80b300447a28fdd0a9a0e1c7ec405581a22e02029cb8904fa2f2a027cf530021012e04d804b079a085c0b98d550c5e0e940a58011038a1f64129854d0a9202dc34a86c309321274053850b01c9012e2ab809b04a600442a68b5f029602dc358801d048901261f88004808b173c09080fb0b4e0a141a481792b3e1ebc46740438242082201ec26f06da167201ac51b04ea09aa00bc001025900462ab80170022006402181f503de078c0fb804925c601bc034803d006a011201ed2e300d201bc86390b920da422483d8fdd2b5a085c10e815b1f3d00d601a90b320ea3f5417584af0242054a01ac36b210e41ac83c80411fb2189401e82eb091200d40da8f9b10d6114c8aa8afa8093004402181f7002e00642079277008a04f4801836b1ff9011684f836b2131010e0088017048a01bc04392e325a2010c022840f255607c40ef8246808b005c00c8011048a01bc9718031027a01141cb9099255607c438c81eb0291011600b8011048a01bc97184d3255607c486f871921161c040a440319ffa0e5c805402d800a05341628fdc802f00c40088557008a116c043850900da005c0f881f7009200b429381b080930044022928b010d00b6016906b200641e47ec90cf219a0124843402d805a0ddc7ee900920f6436c83690890093095c986402da1c23f7c83e906f2016422c06f864f26a1005e0088045010e01b422d80310aae006400b802504a60ba40fd8277005a02e424081da802f4d0c0088045010e01b400b845b0062155c02482532952044c01c84470a5a15ac087404980724c42018d37d04a6) (q (ReplayFast.packedGroup 6 0xe401580230702174c10481191cbe003c045401d8792007200fc0050292002401c802b004609fc00c800d079a00840b9833102e206e41e3801e8057002400c800d0d7a00843ed83af005600b45ae83830e82397c2228c0e805b052c0758012805700141d78331029200e43e883851296298c4b8808b114e22ac04d825321e6061440e834f010a39d43dc807d176e26ec5aa814b114100860028149079a0cc41d780210116094c10d883901090086002833114c6173c0ab85c305950066002800d007200241e681491802174c00c809b015e022c60695790926214c5d48847237a2d6c0a5804300461af40758c2b046601fa00ec17102e5006600280391802174c004800d0292006401180430412022c8ec80808033108c00280391802174c004800d079a052435e8c2b070a08cc3738b91177e0f2408a801904a613640b24019a3b2025a006c005007205240068019185a0054600401980120f3400c808b04a6016401c8021003a30443a086bd0096008a010c0050baa00340a48009007200840118209004b0464008402180120f3400c808b04a6003402c80050012052435e8015010900660048039003200342988097079a14dc00e890b007d006600280190291003600280390292026c045800d003330b41068c00801b026c04592290072002404d808b001a008c05780d904860c6a006c005079a01640a483811be2229c8798e5f0c1230b2004c00d001200645eb8021011600e4103400b80220464005402181360014006800900322f5c0a480151791006600691d9000a108c045800d001204e45e983c70fb6018c0a48019179200845e58343080e2f543e885a5105a02c45cc8b4d05420cd40a5839d1ca203c408081690891008600284230fb602bc1a7811509b205ec0e682511de2125c8614019801a17fc306819c8013108c00c91d9088e46fc07780270fb60efc01c833928060024057857507260a840e8952714fa164c90e804701690026077876b0011006601c8019180200140a48039003230b4367943b12d621641de87bf0e5e022c08c800e8033008404592290031002600280390aae00441368fbb0482100400440218032026c0028011023245f49d183008033001400c809b0072008461780ed0d6e094c08284010256195c3ff94748043111c5af8019220e006e1298c10803300141df808b088e2d7c0228c11002e30bc49a8bad07260a84199898110a6366ca8e80c9172a0e9c0d3808d037e00f200bc045182203b4485872b175a03e4015400d801a005c00c801b17860ca401c8089076a047c2238b5f04a63044acf80c50722016c35e8c2e8037006c00fc09b0111006e04480ef0a9e004200cc039185a00e42238b5b004e30ac5df8081180200642e987f1015e303200cc4230072111c5ad80ef0ed6009c61583b5237e1b2c60085d309961fc442b8855181a207c8a7800b0889005e00b803917a5005e002801701162ebc3ba8329029254cc0bf88551796207405784b2802f026c0068bd7054a15ac5d78bc9000a0a945e98149069e094c5e584070f7213444a1401580220464397400d800a052401c800d010202da006c015023239b400640158112003e04d8010801b00140a4872f1769002e00281cd02f612e429f40058846001400a81d1001e002c14780f30d16037c006801b007205cc04d81410266024403883a6802b002c0068015002e05cc00281bf00160a3c3458339280623ba00bc00f000a002c147800d015e1a2c01c80190026026c36481330c02093c0df9507091a03a40fe924d01ca01ac2cd80f7076d003e002828f001a002c05780e3001e005c0df81c8801f0034005800f066a005604d8132801f002c057800d251e0014147868b0136412cabb80150405001600780050033155c005809b001a02bc34586b30d621cf41d283b700410016006800f0aae002c04d8601026602bc3458019000a412c071924702ba044c405807905420cd40b7957d05b500160078005003e111c005809b01160504072837d0072081c10889b6804302a407240058032003400785570016026c3008133088e02bc3458039258e0edc14a86af09aa037436c86c90a5601e4926813100c252042188004803f003c0058447003600e400e4005884600342ab800b001e026c4a8800500ea058200cc00b001e111c00d8039003200760688c2e8033003c005809b000a1ad4223808b015e00e403f80230566081a007c1730016026c00582990d16043400e800d015e00e40998601067229b4a0193bb0ed21b24477844106be0c3c03b865d0b36040c00c800f001a04cca01833900161a2c14c8a6d11de0c3c9dd80af00720074364810d0cba01dc1af859b0206006c132401d801a002c04d817305320e649dd81328033002c057868b007243944ed84bc802f002c345802102250056005868b04020b0c167833f20b900360068024801f002c057868b00723e947d087b10f5a3e5c2648fa2801b026c005c4230072003c00b800d0016018c356801504a600640328339077e29b4000835f06ca1b244cf801d0eca24ac0e38543003d0076031854f0a920c4c241877a8033155c00a82530022153493093ff01b500560278423002e002c04b808b001e1ab401c8557002a02240328339077e29b4000835f06ca0044a1f86010d4202e4127807303f202ec27d830f094e) (ReplayFast.packedGroup 6 0x2402881490b020082003c005001e00646168149003e17545ad8383026a2e4400480510446008c7958005079a003c00f800900a200640a48b5b185a15ac003401f8032003c616800d181a00740d18ba90a5e096c0594019800a003c0068c0d003a0f344858ba900320e940aa8159172214f41268bbe8033003c01d8c00801b001400e800f079a0524016800d180230142ea82cd173e0dfc09a8b87025200140a4800f180200742ea82cd173e0dfc09a8b87079a2db41049357067a02b2006c005005a0024001800f00a2052497e800d003e0014211802d0012000c97e800d0ba600740a5805108fe0f3402c85a30fb207140a482cd1aaa1cac39f86910946165c277801916f62eb413f80fd05720c841ac857e80331f4c44e9362801b0014004801d02a20f3402c800f00a2052400c8c2d096a0b340064019800a0074007800900a205249b1896d11620d3401a82cd06e2006201ac005029200bc3978f2b010100b60168035007900ee00e800f007500f60e5801c807700ac01783a302a900d600e800f074a055401c802f800a00240288149096a2e42016c01d001e300416682a5173e124c045402b800a0024028814916b613ac011401f985a513c011401d879a26cc002801d00560e140a4800900a235bc4a990f312be22c400f800f1e22209c0168bbf172230cc087402d801201446b7895321e61564abc808a803f001400783cd029230345aa83af2af2551c1a68f110116014c5d08107176d0076002800f02920024028801d237a213c4af8d6f1856211c4548383044605f45bc8bc1027206046178157243d007600e8005029200240288b5d1ade257c45889a118663c444138b45169606045a3401d801e0024028801f003a00b41c28d6f12a6257c45880391466015caa38971172207a45df402d800a00740a4814b001e00240288c2b1806074ca27872f16f2047c00981e51781007e01583af003d00ae00780391855007e002800f079a00240288149070a35bc4af88b1003e04e408d83d5004600d429e401f801201446b7895f11620e141e683d3007215aa00ec005001201440a48c2f1ade257c458801d003e09fc13e8b7b172a060448e401f80120354028401d879a0162007c00900a200ac00f802d000a00bc015800902921eac02887e1001e304400e8023289e2fe200ec005005e00ac3f0800f18220024198814900a200740038b54803b0014017802b0fc2003c608801d176e1f64198814902961bd45c480319142004a00fc005005e00ac00e800902921eac1e6805104ee09fc0118001003e1f843ec800f176e014c60888a107622e8400988d516a9007e00287ab029209fc011802f00560cc41e6801f007600c402c952a80770024028802b003e35bc4af88b1070a00bc00e833112462f0a017c02b00120cc4028802f003e0e145678d6e806b00240c04031800a00240a4818100a500be002802b003a00240a487ab00a21f840078bb7017e056401183a504462d52016c0bd003d00ae2118005003a00240a487ab015e094c1a7808b005600b40188c2f17820f1c08a802e8063001401880af029200240288d6f126210ea018c005005a05240048253011602bc1a7802b003a1eac13f827d004600c45e18181172900c600287ab029209fc011827d015e0074018812b0ca6194464991a716fd00c60028149015e0d3c004802f800a031c11e402d800a0524129808b015e0d3c015801d0f560f34017802d04fe09f401183a3006202840c54031800a00245e18b95041606fc1e29485028629641178250805f09dc016c005029202bc004833100a20f5c4568933087500ae1988220803b06640458253000a00743f0800f07560cc40a487ab0056008c1e888a721e60272015c005003a0e8c3f0800f001201440a48e6d18220554010cb89096a2fe200ec00900a200740dd801f801e303a00ec199088900665a4801316f9003e2838005029200240288331001e0f5c456893308760064007c00525fa003c00e8009075e0cc402885a302921eac13b827f02ae008c1e4820b04560604009829d178244749c28099119a1254042401d800a00240a4873d02e20f1c1e4801f003209f45bf817f0501006619883d7114e43ccabc8280801f0f3402c8009066201442d187ab001e022c914803f136e55e437f838110a605d401188e902ed003e002800925fa054402885a302921eac0078019003a30bc0258bc30046004c10c8099180a39d4a228494803f001400480510292155c102401d800a002497e80511cda2f0439e809b018e027c2ab90b88033001400780090292014401080050662052473686f516fd003e0028009079a01640a4805100321cac00e800f003e00865ca84b51809007e00283310292175437a942b0ed6007c5be837f06024bb200fc331079a0cd436f801f09aa03c43dd8119062e071c42f401f800a0a6c9449080801f001497e8009003200743ec87ab001e01541439394803b0cc43d58c2f003a21843644019a5fa0cc43d580191aaa007600283cd029230bc37a807e80334bf400782771aaa00140048051029206f4617400f837e0cc4004800f185e0604a928966801f06fc0a883310f561f6402a801306a6008c4b3804a801b004c5ca4009807200241e6800d003200ac0118381003e00740078e5f075e022c1298084801f001400481490032))) (q (ReplayFast.packedGroup 5 0x500c51e400b80722d6c0008e6d16964e8c1ed4003800a00240008051029200cc2d48003061a1f1c3678b52800700140a48001007200243f787e104ca00cc7368b4b07d2211c87c80cb11b20eea000c001001a000c6178039185a111c5af80170116006c004800d00a200042238b5f0b56002c5d68d97109223ac01c8c2d000630bc00b808b01da1cac905809b013d002e002800d000200e42238b5f00120144005814914da500c0468c5f0429002e000800d000630bc076872b007230b40048051178606341da811f088e2d7c2d5825d175a242c60880fb01c21e7a001c0010006002c5af80a504a60222005c4470019000e0068447000a00240288001180a00e40a4800d16be0fb40264001800a003401380090d8a108c0028001001a46fc3658447004e0f0c004805102920e540018c0316a60e449f090fb12ba09dc41083e326f60cfc5cf4001800a00340078013001a002c002800d01de1dac22387db00722ea4017802b0ba60be41ca8289030e295400082ff177d002e21191bf0d9603bc3b58447004e002402882530116172c00c830d286a254c46b88f3015e002a00cc00900a22d745d585ab01a5004e0068447004e00e42ba8005001a003e1e1800900a205241c9800f07c612d4046400f867e003601c800717ae2f4c009800f011600640048051000e2f544a9898927c200345a64019800e00245e4800f0116172c0288bd300262f542d487d108fe43cc305889f09ea0074002800717960024007808b02422f4c028801317aa16a40a48bc9131e1efc6cd80cf069203343f4895912b6210446884950d46026401b801909fa201c5b38b99044a22d424f845d028d0076002800900a2001c8798149169a0fb449a87f32a662d9c5cc80f109a9003e0048051000e2f4c0098bd50b52094c5e584070fc625644ad88eb11a2026c00740198296001c5e487db0ba647544eb8031175d004e00383431796111400980071792001c5a68005000e0d0c5e5890b17320024028814909d60c8c5b380bf175d004e00383431796242c5cc8171078e0c8c5d7400f800a002402885a9018e028a006c007001201445ea85a9001a2e6400988b317020b1c4a9400d800e052c0068bcb001201445ea85a90fb613f4085800f10a6215487c8899286a1f8c1a4834b0e56299c5d789ab045a0b82007c0072a6654744508b80801b0024028800717aa16a43ed8407105a05fc3f18b99175e254c45090f32a3a2e02003c3cd003a001c0c48005000e0074166800d02922e840078c1107620d3445390ed0051003e002801d000e0b340068ba106560dfc0a482a50116003c084888a801f0014003801d001a) (q (ReplayFast.packedGroup 2 0x26c223800d0016000c01280050292000400480390fde09947368bc100a216ac99b8a01011e214c5c98bab108e43e446c80ca801b00e4006800f02d600bc600400f80563002006c00b001a00049148280801b001400085d5077a002401c80510292004408c93371402214c42c884712d6361c3fa821502d6) (ReplayFast.packedGroup 1 0x7000600e4000820701162f2400280010292026c00a40038012111c01c80010fde003413292290116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39861 : (runProg 6 (evenMask 217) (s39861,get4 s39861 0) p39861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u128 128),Z7259,(R u1 Z3 1)⟩,⟨(R u84 Z1040 84),Z4186,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1735,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3542,(R (R Z7642 u64 64) u128 128),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4486,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z1879 45),Z5526,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2665,Z6434,Z2665,Z2665⟩⟩,⟨⟨Z491,Z3735,Z491,Z491⟩,⟨Z1393,Z4651,Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,(R (R Z6598 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3995 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3028,(R (R Z6883 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R (R Z7342 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1118 u54 54),Z4368,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1782,(R (R Z4896 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,Z3595,Z7706,Z265⟩,⟨(R u93 Z1281 93),(R Z4523 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1962 118),Z5557,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2763 118),Z6472,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3794,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1416 12),Z4684,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2174 108),(R Z5790 u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2928 113),Z6668,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4015 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1534 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z6068,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3047,(R (R Z7026 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R (R Z7387 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1149,Z4408,Z1149,Z1149⟩,⟨Z1824,Z5129,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6284,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3644,(R (R Z7765 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1333,(R Z4560 u103 103),Z1333,Z1333⟩,⟨Z2031,Z5613,Z2031,Z2031⟩,⟨(R u118 Z2782 118),Z6518,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u12 Z579 12),Z3857,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1452,Z4731,Z1452,Z1452⟩,⟨(R u108 Z2217 108),Z5815,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2975,Z6739,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4034 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨(R u108 Z3086 108),Z7092,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7522,(R u1 Z101 1)⟩,⟨Z1184,Z4447,Z1184,Z1184⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R (R Z7841 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1358,Z4599,Z1358,Z1358⟩,⟨Z2068,(R Z5672 u103 103),Z2068,Z2068⟩,⟨Z2815,Z6560,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z712 80),Z3880,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1486 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2279 108),Z5968,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2994,Z6829,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1024 84),Z4138,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1649 80),(R (R Z4863 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6156,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3158,(R (R Z7169 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7271 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1065,Z4322,Z1065,Z1065⟩,⟨Z1750,(R (R Z4884 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6204,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3547,(R (R Z7666 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1229,Z4492,Z1229,Z1229⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u84 Z2672 84),Z6442,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z503,Z3741,Z503,Z503⟩,⟨Z1400,Z4662,Z1400,Z1400⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R (R Z2866 u54 54) u64 64),Z6614,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4001 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6035,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3032,Z6909,Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7350,Z35⟩,⟨Z1122,Z4381,Z1122,Z1122⟩,⟨Z1800,(R (R Z4900 u8 8) u72 72),Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6250,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3615,(R (R Z7731 u64 64) u128 128),(R Z269 u8 8)⟩,⟨(R u93 Z1293 93),Z4539,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u118 Z1969 118),Z5584,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2770 118),Z6486,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3803,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1423 12),Z4698,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u108 Z2178 108),Z5796,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨Z926,(R (R (R Z4020 u8 8) u72 72) u103 103),Z926,Z926⟩,⟨Z1553,(R (R Z4835 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z7047,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7489,(R u65 Z67 65)⟩,⟨Z1157,Z4418,Z1157,Z1157⟩,⟨Z1831,Z5150,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R (R Z6291 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3652,Z7784,Z300⟩,⟨Z1343,Z4574,Z1343,Z1343⟩,⟨Z2036,Z5622,Z2036,Z2036⟩,⟨(R u118 Z2786 118),Z6528,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3862,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2222 108),Z5848,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2982,Z6755,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4039 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1594 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6124,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u108 Z3094 108),Z7115,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7535,(R u65 Z115 65)⟩,⟨Z1193,Z4458,Z1193,Z1193⟩,⟨(R u108 Z1855 108),Z5434,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z4612,Z1363,Z1363⟩,⟨(R (R Z2079 u72 72) u103 103),Z5678,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2822,(R (R Z6567 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3884,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5990,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2998,Z6839,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1028 84),Z4152,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4867 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6166 u64 64) u128 128),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3182 u54 54) u64 64),Z7209,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7307,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4342,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,(R (R Z4888 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6220,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3569,(R (R Z7687 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1236,Z4504,Z1236,Z1236⟩,⟨Z1937,Z5545,Z1937,Z1937⟩,⟨(R Z2705 u54 54),Z6452,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z508 u76 76),Z3760,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1407,Z4668,Z1407,Z1407⟩,⟨(R Z2158 u44 44),Z5754,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2872,Z6622,Z2872,Z2872⟩⟩,⟨⟨Z883,(R (R Z4006 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1510 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,Z6950,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,Z7354,(R u1 Z39 1)⟩,⟨(R u118 Z1131 118),Z4386,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1813 u103 103),Z5089,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6258,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z282,Z3619,Z7739,Z282⟩,⟨Z1309,Z4547,Z1309,Z1309⟩,⟨Z1987,Z5589,Z1987,Z1987⟩,⟨(R u118 Z2774 118),Z6494,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3827,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1432 12),Z4707,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨Z2958,(R (R Z6700 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z936,(R (R Z4025 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1557 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z6094,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3061,Z7059,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7500 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1165,Z4430,Z1165,Z1165⟩,⟨(R Z1842 u44 44),Z5163,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2602 113),Z6358,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3675,(R (R Z7796 u64 64) u128 128),(R u15 Z320 15)⟩,⟨Z1348,Z4583,Z1348,Z1348⟩,⟨Z2044,Z5652,Z2044,Z2044⟩,⟨Z2796,Z6536,Z2796,Z2796⟩⟩,⟨⟨Z671,Z3868,Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z4759 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z5883,Z2235,Z2235⟩,⟨Z2986,Z6769,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4044 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1628 u64 64),(R (R Z4855 u8 8) u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2396 45),Z6132,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7129,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R (R Z7577 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1198,Z4463,Z1198,Z1198⟩,⟨(R u108 Z1859 108),Z5470,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2652 u20 20),Z6410,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z459,Z3715,Z459,Z459⟩,⟨Z1374,(R Z4624 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6578,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z3978 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1494 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5998,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3005,Z6848,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1032 84),Z4163,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4872 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6178,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3232 u64 64),Z7242,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R (R Z7319 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1096,Z4358,Z1096,Z1096⟩,⟨Z1762,(R (R Z4892 u8 8) u72 72),Z1762,Z1762⟩,⟨Z2522,Z6228,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3575,(R (R Z7696 u64 64) u128 128),Z247⟩,⟨(R u84 Z1245 84),Z4511,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u118 Z1953 118),Z5549,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2719 113),Z6460,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3765,Z512,Z512⟩,⟨Z1411,Z4676,Z1411,Z1411⟩,⟨(R u108 Z2164 108),(R Z5767 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2891 u128 128),Z6658,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4011 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z6058,Z2329,Z2329⟩,⟨Z3043,Z6993,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,Z7364,(R u1 Z43 1)⟩,⟨(R u118 Z1139 118),Z4394,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1818,(R Z5119 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6270,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3635,(R (R Z7747 u64 64) u128 128),Z292⟩,⟨Z1323,Z4553,Z1323,Z1323⟩,⟨Z1998,Z5605,Z1998,Z1998⟩,⟨(R u118 Z2778 118),Z6502,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z564 u79 79),Z3848,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1444 84),Z4722,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2212 u44 44),Z5806,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,(R (R Z6708 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4030 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4843 u8 8) u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2362 109),Z6102,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7085,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R Z7511 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1170,Z4436,Z1170,Z1170⟩,⟨Z1847,Z5190,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3684,(R (R Z7814 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z4588,Z1354,Z1354⟩,⟨(R Z2054 u8 8),Z5666,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2803,Z6548,Z2803,Z2803⟩⟩,⟨⟨(R Z696 u13 13),Z3876,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1479 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u108 Z2271 108),Z5954,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2990,(R (R Z6778 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1020 84),Z4130,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z4859 u8 8) u72 72),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6140,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7144 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R (R Z7604 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1203,Z4470,Z1203,Z1203⟩,⟨(R u108 Z1864 108),Z5507,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z471 12),Z3721,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1382,(R Z4639 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5704,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z6590,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z3991 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6016,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,(R (R Z6862 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1036 84),Z4175,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1723,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6186,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,Z7251,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3261 u128 128),(R (R Z7264 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u84 Z1041 84),Z4187,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1736,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3543,Z7648,(R u84 Z177 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4487,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z1905 109),Z5528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),Z6436,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z492,Z3737,Z492,Z492⟩,⟨Z1394,Z4655,Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2859,(R (R Z6599 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3996 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6030,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,Z6903,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7343,(R u65 Z31 65)⟩,⟨(R Z1119 u54 54),Z4370,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1788,(R (R Z4897 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z266,Z3596,(R (R Z7711 u64 64) u128 128),Z266⟩,⟨(R u93 Z1286 93),Z4527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5569,Z1963,Z1963⟩,⟨(R u118 Z2764 118),Z6478,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u12 Z522 12),Z3795,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1417,Z4687,Z1417,Z1417⟩,⟨(R u108 Z2175 108),(R Z5792 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2933 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4016 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1535 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),Z6070,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3048,(R (R Z7035 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R (R Z7394 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1151,Z4410,Z1151,Z1151⟩,⟨Z1825,(R Z5130 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6286,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3645,Z7770,(R Z297 u72 72)⟩,⟨Z1335,Z4563,Z1335,Z1335⟩,⟨Z2032,Z5614,Z2032,Z2032⟩,⟨(R u118 Z2783 118),Z6520,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3858,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u84 Z1454 84),Z4732,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u108 Z2218 108),Z5816,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2976,Z6740,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4035 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1583 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6118,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3088 108),Z7093,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,Z7525,(R u1 Z102 1)⟩,⟨Z1187,Z4448,Z1187,Z1187⟩,⟨(R u108 Z1852 108),Z5428,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3694,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z4603,Z1359,Z1359⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨Z2817,Z6562,Z2817,Z2817⟩⟩,⟨⟨Z722,Z3881,Z722,Z722⟩,⟨(R u93 Z1487 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2280 108),Z5974,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2995,Z6831,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1025 84),Z4142,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1654 u128 128),(R (R Z4864 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6158,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3179 u54 54) u64 64),Z7182,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R Z7282 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4330,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,(R (R Z4885 u8 8) u72 72),Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6210,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3550,(R (R Z7677 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1231,Z4494,Z1231,Z1231⟩,⟨Z1925,Z5533,Z1925,Z1925⟩,⟨(R u84 Z2673 84),Z6444,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨Z1402,Z4663,Z1402,Z1402⟩,⟨Z2154,Z5724,Z2154,Z2154⟩,⟨(R u118 Z2867 118),Z6616,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4002 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z6036,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3033,Z6921,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z7351,(R u1 Z36 1)⟩,⟨(R u118 Z1125 118),Z4382,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1801,(R (R Z4901 u8 8) u72 72),Z1801,Z1801⟩,⟨(R u113 Z2551 113),Z6252,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3616,Z7733,(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),Z4542,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5585,Z1972,Z1972⟩,⟨(R u118 Z2771 118),Z6488,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z554,Z3821,Z554,Z554⟩,⟨(R u12 Z1425 12),Z4700,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z927,(R (R Z4022 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6088,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,Z7050,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7491,(R u65 Z68 65)⟩,⟨Z1158,Z4420,Z1158,Z1158⟩,⟨Z1834,Z5158,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3656,Z7785,(R u15 Z314 15)⟩,⟨Z1344,Z4576,Z1344,Z1344⟩,⟨Z2038,Z5623,Z2038,Z2038⟩,⟨Z2787,(R (R Z6530 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3863,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4756 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2223 108),Z5849,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2983,Z6756,Z2983,Z2983⟩⟩,⟨⟨Z979,(R (R Z4040 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1604 u79 79),(R (R Z4852 u8 8) u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2393 45),Z6126,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u108 Z3098 108),(R (R Z7117 u64 64) u128 128),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R Z7538 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1195,Z4459,Z1195,Z1195⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨Z2649,Z6404,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z4616,Z1368,Z1368⟩,⟨(R (R Z2080 u72 72) u103 103),Z5679,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2828,(R (R Z6568 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3885,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5992,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2999,Z6840,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1029 84),Z4156,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6168 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u118 Z3202 118),Z7212,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7308,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4343,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1759,(R (R Z4889 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6222,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,Z7688,(R u65 Z233 65)⟩,⟨(R u84 Z1238 84),Z4506,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1945 u54 54),Z5546,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6454,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z509 u76 76),Z3761,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1408,Z4670,Z1408,Z1408⟩,⟨(R Z2159 u44 44),Z5755,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u118 Z2878 118),Z6624,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z900,(R (R Z4007 u8 8) u72 72),Z900,Z900⟩,⟨(R u93 Z1527 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6050,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,Z6951,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,Z7356,(R u1 Z40 1)⟩,⟨Z1132,Z4388,Z1132,Z1132⟩,⟨(R Z1814 u103 103),Z5105,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6260,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z283,Z3620,(R (R Z7740 u64 64) u128 128),Z283⟩,⟨Z1316,Z4548,Z1316,Z1316⟩,⟨Z1990,Z5592,Z1990,Z1990⟩,⟨(R u118 Z2775 118),Z6496,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3829,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1440,Z4712,Z1440,Z1440⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨Z2959,Z6702,Z2959,Z2959⟩⟩,⟨⟨Z953,(R (R Z4026 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1564 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6096,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3067,(R (R Z7067 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z7502,Z88⟩,⟨Z1166,Z4431,Z1166,Z1166⟩,⟨(R Z1844 u44 44),(R Z5168 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2603 113),Z6360,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3677,Z7805,(R Z323 u8 8)⟩,⟨Z1349,Z4584,Z1349,Z1349⟩,⟨Z2047,Z5653,Z2047,Z2047⟩,⟨Z2797,Z6538,Z2797,Z2797⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3873,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z5899,Z2241,Z2241⟩,⟨Z2987,Z6770,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4046 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4856 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6134,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7133,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z7588,(R u65 Z126 65)⟩,⟨Z1199,Z4466,Z1199,Z1199⟩,⟨Z1860,Z5471,Z1860,Z1860⟩,⟨(R Z2653 u20 20),Z6412,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u12 Z460 12),Z3716,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1376,(R Z4627 u103 103),Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z5694,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2836 u103 103),Z6580,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z3979 u8 8) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z6000,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,Z6850,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1033 84),Z4164,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4873 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3233 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,Z7323,(R u65 Z27 65)⟩,⟨Z1101,Z4362,Z1101,Z1101⟩,⟨Z1763,(R (R Z4893 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z255,Z3589,Z7697,Z255⟩,⟨(R Z1251 u72 72),Z4512,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u118 Z1956 118),Z5550,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2720 113),Z6462,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3771,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1412,Z4679,Z1412,Z1412⟩,⟨(R u108 Z2165 108),Z5775,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4012 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,(R (R Z7008 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R (R Z7369 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u118 Z1140 118),Z4395,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1819,Z5120,Z1819,Z1819⟩,⟨Z2575,Z6272,Z2575,Z2575⟩⟩,⟨⟨Z293,Z3639,Z7756,Z293⟩,⟨Z1327,Z4556,Z1327,Z1327⟩,⟨Z1999,Z5608,Z1999,Z1999⟩,⟨(R u118 Z2779 118),Z6504,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u12 Z567 12),Z3849,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1446,Z4724,Z1446,Z1446⟩,⟨(R Z2213 u44 44),Z5811,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2968,(R (R Z6710 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4031 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6104,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3080,Z7086,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z7513,(R u1 Z92 1)⟩,⟨Z1172,Z4442,Z1172,Z1172⟩,⟨Z1848,Z5419,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3688,(R (R Z7816 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1355,Z4594,Z1355,Z1355⟩,⟨(R Z2055 u8 8),Z5668,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2804,Z6554,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z708 80),Z3877,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4765 u8 8) u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 Z2273 108),Z5958,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2991,Z6809,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1021 84),Z4131,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1638 80),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2420 109),Z6146,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7148,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R (R Z7611 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1205,Z4471,Z1205,Z1205⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨(R u84 Z2661 84),Z6420,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u12 Z472 12),Z3722,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,(R Z4640 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z5708,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z3992 u8 8) u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2304 45),Z6020,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3020,(R (R Z6873 u64 64) u128 128),Z3020,Z3020⟩⟩,⟨⟨(R u84 Z1037 84),Z4179,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1729,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6188,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3255,Z7254,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7266,(R u1 Z8 1)⟩,⟨Z1042,Z4314,Z1042,Z1042⟩,⟨Z1737,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3545,(R (R Z7651 u64 64) u128 128),(R u84 Z183 84)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4490,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2669 84),Z6438,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z495,Z3738,Z495,Z495⟩,⟨Z1395,Z4656,Z1395,Z1395⟩,⟨Z2133,Z5721,Z2133,Z2133⟩,⟨(R (R Z2862 u54 54) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3998 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6032,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3030,Z6905,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,Z7344,(R u65 Z32 65)⟩,⟨(R Z1120 u54 54),Z4374,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1789,(R (R Z4898 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6246,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3613,(R (R Z7722 u64 64) u128 128),Z267⟩,⟨(R u93 Z1287 93),Z4531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u118 Z1966 118),Z5570,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2768 118),Z6480,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3799,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u12 Z1419 12),Z4688,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2176 108),(R Z5794 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2934 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1536 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),Z6072,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,(R (R Z7036 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R (R Z7396 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1154,Z4411,Z1154,Z1154⟩,⟨Z1828,Z5132,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6288,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z3649,Z7773,Z298⟩,⟨Z1337,Z4567,Z1337,Z1337⟩,⟨Z2033,Z5618,Z2033,Z2033⟩,⟨(R u118 Z2784 118),Z6524,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3860,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u84 Z1457 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u108 Z2219 108),(R Z5819 u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2978,(R (R Z6747 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4036 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1590 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z6120,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u108 Z3092 108),(R (R Z7094 u64 64) u128 128),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R Z7530 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1191,Z4450,Z1191,Z1191⟩,⟨(R u108 Z1853 108),Z5430,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,(R (R Z6398 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z4604,Z1360,Z1360⟩,⟨Z2073,Z5674,Z2073,Z2073⟩,⟨Z2818,Z6564,Z2818,Z2818⟩⟩,⟨⟨(R u15 Z742 15),Z3882,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1488 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2282 108),Z5980,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2996,Z6833,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1026 84),Z4146,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1659,(R (R Z4865 u8 8) u72 72),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z6162,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7291 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4332,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,(R (R Z4886 u8 8) u72 72),Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6212,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,(R (R Z7684 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u84 Z1232 84),Z4500,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1928,(R Z5543 u103 103),Z1928,Z1928⟩,⟨(R u84 Z2674 84),(R (R Z6446 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3758,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1403,Z4666,Z1403,Z1403⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨(R u118 Z2869 118),Z6618,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4004 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6038,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3034,Z6929,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R (R Z7352 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1127,Z4383,Z1127,Z1127⟩,⟨Z1811,(R (R Z4902 u8 8) u72 72),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z6254,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3617,Z7735,(R Z273 u8 8)⟩,⟨Z1304,Z4543,Z1304,Z1304⟩,⟨Z1983,Z5587,Z1983,Z1983⟩,⟨(R u118 Z2772 118),(R (R Z6490 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z558,Z3823,Z558,Z558⟩,⟨Z1426,Z4702,Z1426,Z1426⟩,⟨Z2182,Z5799,Z2182,Z2182⟩,⟨Z2949,Z6696,Z2949,Z2949⟩⟩,⟨⟨Z929,(R (R Z4023 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1555 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z6090,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3054,Z7054,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7492,(R u65 Z69 65)⟩,⟨Z1160,Z4422,Z1160,Z1160⟩,⟨Z1837,Z5159,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3671,(R (R Z7786 u64 64) u128 128),(R u15 Z315 15)⟩,⟨Z1346,Z4578,Z1346,Z1346⟩,⟨Z2041,Z5624,Z2041,Z2041⟩,⟨Z2789,(R (R Z6532 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3864,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2224 108),Z5852,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2984,(R (R Z6763 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z980,(R (R Z4042 u8 8) u72 72),Z980,Z980⟩,⟨Z1606,(R (R Z4853 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z6128,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3100 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R (R Z7545 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1196,Z4460,Z1196,Z1196⟩,⟨Z1857,(R Z5465 u103 103),Z1857,Z1857⟩,⟨(R Z2650 u20 20),Z6406,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z452 65),Z3712,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z4618,Z1369,Z1369⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2831,Z6570,Z2831,Z2831⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3886,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5994,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3000,Z6842,Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4160 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4869 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6170,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3207 u128 128),Z7221,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7311,(R u65 Z24 65)⟩,⟨Z1091,Z4347,Z1091,Z1091⟩,⟨Z1760,(R (R Z4890 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6224,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,Z7689,(R u65 Z239 65)⟩,⟨(R u84 Z1240 84),Z4507,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1948 u54 54),Z5547,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6456,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z510,Z3762,Z510,Z510⟩,⟨Z1409,Z4671,Z1409,Z1409⟩,⟨(R Z2160 u44 44),(R Z5762 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u118 Z2879 118),(R (R Z6626 u64 64) u128 128),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z901,(R (R Z4008 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1528 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6052,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,Z6953,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R (R Z7361 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u118 Z1134 118),(R Z4390 u103 103),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1815,Z5117,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6262,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z3632,Z7742,Z290⟩,⟨Z1321,Z4550,Z1321,Z1321⟩,⟨Z1995,Z5595,Z1995,Z1995⟩,⟨(R u118 Z2776 118),Z6498,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z562 u76 76),Z3830,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1441 84),Z4719,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2210 u44 44),Z5804,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2962,Z6704,Z2962,Z2962⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4027 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2360 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7082,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z7503,(R u1 Z89 1)⟩,⟨Z1167,Z4432,Z1167,Z1167⟩,⟨Z1845,Z5175,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6362,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3679,Z7806,(R (R Z347 u72 72) u79 79)⟩,⟨Z1350,Z4586,Z1350,Z1350⟩,⟨(R Z2052 u8 8),Z5654,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2801,Z6540,Z2801,Z2801⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3874,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4761 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2269 108),Z5907,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2988,Z6771,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4047 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4857 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6136,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7596 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1200,Z4467,Z1200,Z1200⟩,⟨(R u108 Z1861 108),(R Z5484 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2654 u20 20),Z6414,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨Z1380,(R Z4628 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z5696,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2837 u103 103),Z6586,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z3980 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3009,(R (R Z6855 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1034 84),Z4167,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4874 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6182,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3234 u64 64),Z7248,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,(R (R Z7331 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1107,Z4364,Z1107,Z1107⟩,⟨Z1765,(R (R Z4894 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3591,Z7699,Z256⟩,⟨Z1254,Z4515,Z1254,Z1254⟩,⟨(R u118 Z1960 118),Z5552,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2726 113),Z6464,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3773,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1413,Z4680,Z1413,Z1413⟩,⟨(R u108 Z2166 108),Z5777,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2921 113),Z6662,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z908,(R (R Z4013 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 Z1532 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6064,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,Z7013,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,Z7371,(R u1 Z45 1)⟩,⟨Z1142,Z4399,Z1142,Z1142⟩,⟨Z1821,Z5124,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6278,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3641,Z7757,(R Z294 u72 72)⟩,⟨Z1329,(R Z4558 u103 103),Z1329,Z1329⟩,⟨Z2001,(R Z5609 u103 103),Z2001,Z2001⟩,⟨(R u118 Z2780 118),Z6510,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u12 Z568 12),Z3854,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u84 Z1448 84),Z4726,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2214 u44 44),Z5812,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2970,(R (R Z6712 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z962,(R (R Z4032 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z4845 u8 8) u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2364 109),Z6106,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u108 Z3081 108),Z7089,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,Z7516,(R u1 Z99 1)⟩,⟨Z1175,Z4443,Z1175,Z1175⟩,⟨(R u108 Z1849 108),Z5422,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3689,(R (R Z7817 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1356,Z4595,Z1356,Z1356⟩,⟨(R Z2056 u8 8),Z5669,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2807,Z6556,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z709 80),Z3878,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),(R (R Z4766 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2274 108),Z5964,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2992,(R (R Z6817 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1022 84),Z4132,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1640 80),(R (R Z4861 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7151 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R (R Z7622 u64 64) u128 128),Z139⟩,⟨Z1210,Z4476,Z1210,Z1210⟩,⟨Z1871,(R Z5524 u103 103),Z1871,Z1871⟩,⟨(R u84 Z2663 84),Z6426,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u12 Z475 12),Z3724,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1386,(R Z4644 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2116 109),Z5714,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z6594,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z3993 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1500,(R (R Z4813 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6024,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3023,(R (R Z6880 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1038 84),Z4183,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1730,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7269,(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),Z4318,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,(R (R Z4883 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6202,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3546,(R (R Z7659 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1228 84),Z4491,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1920 u103 103),Z5530,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2671,Z6440,Z2671,Z2671⟩⟩,⟨⟨Z502,Z3739,Z502,Z502⟩,⟨Z1396,Z4659,Z1396,Z1396⟩,⟨Z2136,Z5722,Z2136,Z2136⟩,⟨(R (R Z2864 u54 54) u64 64),Z6606,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4000 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,Z6907,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7345,(R u65 Z34 65)⟩,⟨(R Z1121 u54 54),Z4379,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1791,(R (R Z4899 u8 8) u72 72),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6248,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z268 u8 8),Z3614,(R (R Z7729 u64 64) u128 128),(R Z268 u8 8)⟩,⟨(R u93 Z1292 93),Z4535,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u118 Z1967 118),Z5571,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2769 118),Z6484,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u15 Z529 15),Z3800,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1420,Z4691,Z1420,Z1420⟩,⟨(R u108 Z2177 108),(R Z5795 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2939 113),Z6690,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1552,(R (R Z4834 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3050,Z7039,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R (R Z7397 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨Z1830,Z5148,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z6290 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3651,(R (R Z7775 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1341,Z4568,Z1341,Z1341⟩,⟨Z2035,Z5619,Z2035,Z2035⟩,⟨(R u118 Z2785 118),Z6526,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3861,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R Z1462 u76 76),(R (R Z4754 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u108 Z2220 108),(R Z5821 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2979,Z6754,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4038 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1592 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z6122,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,(R (R Z7106 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z7533,(R u1 Z104 1)⟩,⟨Z1192,Z4456,Z1192,Z1192⟩,⟨Z1854,Z5433,Z1854,Z1854⟩,⟨Z2628,(R (R Z6400 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z4610,Z1362,Z1362⟩,⟨(R (R Z2078 u72 72) u103 103),Z5677,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2820,(R (R Z6566 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3883,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2285 108),Z5988,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2997,(R (R Z6838 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1027 84),Z4147,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4866 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6164,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3181 u64 64),Z7206,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R (R Z7292 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z4340 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R (R Z4887 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6218,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3566,(R (R Z7686 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u84 Z1234 84),Z4502,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1931,Z5544,Z1931,Z1931⟩,⟨Z2675,(R (R Z6448 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z507 u76 76),Z3759,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,Z4667,Z1406,Z1406⟩,⟨(R Z2157 u44 44),Z5752,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u118 Z2870 118),Z6620,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4005 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4822 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z6040,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3035,(R (R Z6931 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7353,(R u1 Z38 1)⟩,⟨(R u118 Z1128 118),Z4384,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1812 u103 103),(R (R Z4903 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6256,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z281,Z3618,Z7738,Z281⟩,⟨Z1307,Z4546,Z1307,Z1307⟩,⟨Z1984,Z5588,Z1984,Z1984⟩,⟨(R u118 Z2773 118),(R (R Z6492 u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3826,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),Z4706,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2187,Z5800,Z2187,Z2187⟩,⟨Z2953,(R (R Z6698 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z934,(R (R Z4024 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4838 u8 8) u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2357 109),Z6092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3056,Z7057,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7495,(R u65 Z70 65)⟩,⟨Z1161,Z4426,Z1161,Z1161⟩,⟨(R Z1839 u44 44),Z5162,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),Z6354,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3672,(R (R Z7795 u64 64) u128 128),(R u15 Z318 15)⟩,⟨Z1347,Z4580,Z1347,Z1347⟩,⟨Z2042,(R Z5625 u103 103),Z2042,Z2042⟩,⟨Z2795,Z6534,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z4758 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2225 108),Z5879,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2985,Z6766,Z2985,Z2985⟩⟩,⟨⟨Z988,(R (R Z4043 u8 8) u72 72),Z988,Z988⟩,⟨(R Z1627 u16 16),(R (R Z4854 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6130,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3105,Z7128,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R (R Z7556 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1197,Z4462,Z1197,Z1197⟩,⟨(R u108 Z1858 108),Z5467,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2651 u20 20),Z6408,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z455,Z3713,Z455,Z455⟩,⟨Z1370,Z4620,Z1370,Z1370⟩,⟨Z2083,(R Z5683 u103 103),Z2083,Z2083⟩,⟨(R Z2834 u103 103),Z6572,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3927,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1493 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5996,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3004,(R (R Z6847 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u84 Z1031 84),Z4162,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4870 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6172,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3211,(R (R Z7237 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z7314,(R u65 Z25 65)⟩,⟨Z1095,Z4350,Z1095,Z1095⟩,⟨Z1761,(R (R Z4891 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6226,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3574,Z7691,Z244⟩,⟨Z1242,Z4510,Z1242,Z1242⟩,⟨Z1951,Z5548,Z1951,Z1951⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6458,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z511 u76 76),Z3763,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1410,Z4675,Z1410,Z1410⟩,⟨(R Z2162 u44 44),(R Z5764 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u118 Z2882 118),(R (R Z6628 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4010 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6054,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3042,(R (R Z6991 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7362,(R u1 Z42 1)⟩,⟨(R u118 Z1137 118),(R Z4392 u103 103),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1817 u103 103),Z5118,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6264,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3633,Z7745,Z291⟩,⟨Z1322,Z4551,Z1322,Z1322⟩,⟨Z1996,Z5599,Z1996,Z1996⟩,⟨(R u118 Z2777 118),Z6500,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3847,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1443,Z4720,Z1443,Z1443⟩,⟨(R Z2211 u44 44),Z5805,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2964,(R (R Z6706 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4028 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7084,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,Z7506,(R u1 Z90 1)⟩,⟨Z1169,Z4434,Z1169,Z1169⟩,⟨(R u108 Z1846 108),Z5176,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3680,(R (R Z7807 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1353,Z4587,Z1353,Z1353⟩,⟨(R Z2053 u8 8),Z5660,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2802,Z6546,Z2802,Z2802⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3875,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4762 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2270 108),Z5939,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2989,Z6773,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4048 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z4858 u8 8) u72 72),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6138,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7137,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,Z7599,(R u65 Z128 65)⟩,⟨Z1201,Z4468,Z1201,Z1201⟩,⟨(R u108 Z1862 108),Z5492,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2659,Z6416,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z470 12),Z3719,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1381,(R Z4638 u103 103),Z1381,Z1381⟩,⟨Z2107,Z5697,Z2107,Z2107⟩,⟨(R Z2838 u103 103),Z6588,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z3990 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6008,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3011,Z6857,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1035 84),Z4168,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1712,(R (R Z4875 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z6184,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3235 u64 64),Z7249,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3335,Z7332,(R u65 Z29 65)⟩,⟨(R Z1117 u54 54),Z4366,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1770,(R (R Z4895 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z3594,(R (R Z7704 u64 64) u128 128),Z264⟩,⟨(R u29 Z1255 29),Z4516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5556,Z1961,Z1961⟩,⟨(R u118 Z2762 118),Z6470,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3793,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1414,Z4683,Z1414,Z1414⟩,⟨Z2171,Z5783,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6666,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4014 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1533 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6066,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,(R (R Z7015 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R (R Z7376 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1148,Z4402,Z1148,Z1148⟩,⟨Z1822,Z5125,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3642,(R (R Z7758 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1330,(R Z4559 u103 103),Z1330,Z1330⟩,⟨Z2030,Z5610,Z2030,Z2030⟩,⟨(R u118 Z2781 118),Z6512,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u12 Z573 12),Z3855,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1450 84),Z4730,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2215,Z5814,Z2215,Z2215⟩,⟨Z2973,Z6738,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4033 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z6108,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3082,Z7091,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z7521 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1181,Z4444,Z1181,Z1181⟩,⟨Z1850,(R Z5423 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6390,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3690,(R (R Z7839 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1357,Z4596,Z1357,Z1357⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨Z2810,Z6558,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z711 80),Z3879,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1485 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2276 108),Z5966,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2993,(R (R Z6828 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1023 84),Z4134,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1646 80),(R (R Z4862 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6154,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7162 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R (R Z7629 u64 64) u128 128),Z141⟩,⟨Z1216,Z4478,Z1216,Z1216⟩,⟨(R u45 Z1873 45),Z5525,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2664 84),Z6428,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z478,Z3733,Z478,Z478⟩,⟨Z1390,(R Z4648 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z6596,Z2847,Z2847⟩⟩,⟨⟨Z830,(R (R Z3994 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 Z1501 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6026 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3026,(R (R Z6882 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1039 84),Z4184,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1734,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3259 u128 128),Z7257,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39861 ok39861)
