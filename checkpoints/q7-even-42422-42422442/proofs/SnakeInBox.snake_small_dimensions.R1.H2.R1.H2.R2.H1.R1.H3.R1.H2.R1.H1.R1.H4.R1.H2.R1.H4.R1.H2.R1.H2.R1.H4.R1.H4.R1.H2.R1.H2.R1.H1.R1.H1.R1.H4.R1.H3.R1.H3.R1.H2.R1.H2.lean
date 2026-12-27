import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s19272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645107840745496) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 15033172032) (lf 1482805) (lf 1482805)) (lf 9076798002144061571270) (lf 3219847)) (node (node (lf 1253513) (lf 1134992876326191132) (lf 1253513) (lf 1253513)) (node (lf 4094074909) (lf 7305550239107557474312) (lf 4094074909) (lf 4094074909)) (lf 794719) (lf 3195205)) (node (node (lf 10537312389) (lf 109961766567966) (lf 10537312389) (lf 10537312389)) (node (lf 44535120453641) (lf 135251071254566) (lf 44535120453641) (lf 44535120453641)) (lf 16443580645) (lf 734173610880778264)) (node (node (lf 846763051944411276) (lf 524334) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8707854109071898132620) (lf 9076870055333542608976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317522337872) (lf 548908))) (node (node (node (lf 1409359877) (lf 1008889885857513496) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 9298167931624653324364) (lf 1499191) (lf 1499191)) (lf 119311441666201) (lf 3277079)) (node (node (lf 9887797121270128132100) (lf 7896026204447548293148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523341879) (lf 7305793433487435923464) (lf 8523341879) (lf 8523341879)) (lf 1843297) (lf 3408215)) (node (node (lf 100615985504407) (lf 139646432821292) (lf 100615985504407) (lf 100615985504407)) (node (lf 128106595147973) (lf 118760544075846) (lf 128106595147973) (lf 128106595147973)) (lf 16040927463) (lf 878288799225069596)) (node (node (lf 319523) (lf 100067638165556) (lf 319523) (lf 319523)) (lf 6510223433) (lf 13798732086115580952630) (lf 918833285130903604))) (node (node (node (lf 7231862348606289805445) (lf 7896026202248525037592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1405154423445291032) (lf 11006148635) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 104576584825608356753915930) (lf 3162407)) (node (node (lf 1171597) (lf 117658213859356) (lf 1171597) (lf 1171597)) (node (lf 680003) (lf 8781695088973470040072) (lf 680003) (lf 680003)) (lf 1153045214564909264) (lf 3178857)) (node (node (lf 7896026205551489900678) (lf 139646432968748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1663051) (lf 130857453863016) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 89620801224734)) (node (node (lf 1368229) (lf 138550545711156) (lf 1368229) (lf 1368229)) (lf 14564352149) (lf 2056427) (lf 1597504))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (node (lf 94905178124558540946620442) (lf 16846274670) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510321693) (lf 3408183)) (node (node (lf 1220629) (lf 86865713938462) (lf 1220629) (lf 1220629)) (node (lf 6912925767) (lf 8781623034677966864398) (lf 6912925767) (lf 6912925767)) (lf 1990891) (lf 3219847)) (node (node (lf 828746454143238280) (lf 1144052852273938476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100344827939107644646129676) (lf 8560262135479863541828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1040495) (lf 1144001175226966046)) (node (node (lf 11068316684945203691532) (lf 138550679928886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48934106587207) (lf 115457101795695841518534718) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 1144052852273938496) (lf 64324987412517) (lf 64324987412517)) (lf 9076798002144061472918) (lf 3449251)) (node (node (lf 1006739467) (lf 900805692213280796) (lf 1006739467) (lf 1006739467)) (node (lf 8389107741) (lf 101164197019656) (lf 8389107741) (lf 8389107741)) (lf 8523604055) (lf 3539273)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 118759604551736) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901) (lf 878301993096364056)) (node (node (lf 8117414155484147122316) (lf 963882476215304238) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436399631) (lf 8781713147352444665944) (lf 5436399631) (lf 5436399631)) (lf 16577880243) (lf 139646432993324))) (node (node (node (lf 2483134469) (lf 819738698689396760) (lf 2483134469) (lf 2483134469)) (node (lf 65424633258023) (lf 9371954913417183887446) (lf 65424633258023) (lf 65424633258023)) (lf 123709622395033) (lf 3473693)) (node (node (lf 10537246853) (lf 963856087936139292) (lf 10537246853) (lf 10537246853)) (node (lf 12819292319) (lf 8781532959386884407304) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315920) (lf 3391835)) (node (node (lf 118209782161559) (lf 12080021548) (lf 118209782161559) (lf 118209782161559)) (node (lf 128107668906183) (lf 135253218738246) (lf 128107668906183) (lf 128107668906183)) (lf 16577847527) (lf 878301993364799516)) (node (node (lf 1368227) (lf 12080119860) (lf 1368227) (lf 1368227)) (lf 6510223437) (lf 140204310323415) (lf 107214598045750))) (node (node (node (lf 4764803079) (lf 918817891968090136) (lf 4764803079) (lf 4764803079)) (node (lf 12416622745) (lf 16845930564) (lf 12416622745) (lf 12416622745)) (lf 2056413) (lf 3326247)) (node (node (lf 1155209) (lf 9298167905236374257692) (lf 1155209) (lf 1155209)) (node (lf 1728707) (lf 118756651761676) (lf 1728707) (lf 1728707)) (lf 942183) (lf 3285391)) (node (node (lf 31337759301653) (lf 1135017065582231596) (lf 31337759301653) (lf 31337759301653)) (node (lf 15772262603) (lf 17181802604) (lf 15772262603) (lf 15772262603)) (lf 7315497005) (lf 900806791725080606)) (node (node (lf 1515685) (lf 963870381587300406) (lf 1515685) (lf 1515685)) (lf 16443449541) (lf 14020088513050138345532) (lf 1135017065582231619))) (node (node (node (lf 1188963496369373188) (lf 138548666662936) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1548443) (lf 16846340214) (lf 1548443) (lf 1548443)) (lf 1843421) (lf 3359035)) (node (node (lf 86321931657363) (lf 1134993975837835294) (lf 86321931657363) (lf 86321931657363)) (node (lf 1035945575462789314) (lf 135249863294996) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1990819) (lf 3473789)) (node (node (lf 972878684850651272) (lf 1144013269854748718) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 130305886871749) (lf 9076870048736472842308) (lf 130305886871749) (lf 130305886871749)) (lf 8523735143) (lf 98960543219756)) (node (node (lf 25841409253391) (lf 13422362688) (lf 25841409253391) (lf 25841409253391)) (lf 65426915254295) (lf 9445881521099733975230) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 86871619387416) (lf 1597575) (lf 1597575)) (node (lf 64325524299813) (lf 123158724870216) (lf 64325524299813) (lf 64325524299813)) (lf 53332287348761) (lf 3383707)) (node (node (lf 13624270987) (lf 10469359644) (lf 13624270987) (lf 13624270987)) (node (lf 138551150149788) (lf 127552476479496) (lf 138551150149788) (lf 138551150149788)) (lf 8523603999) (lf 3490125)) (node (node (lf 47830836371463) (lf 139648580960286) (lf 47830836371463) (lf 47830836371463)) (node (lf 57730333810761) (lf 108864805060676) (lf 57730333810761) (lf 57730333810761)) (lf 7449944167) (lf 963877532842246168)) (node (node (lf 10551960982613777399822) (lf 14362001454) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12322848423588385046542) (lf 16980549875) (lf 117658683621422))) (node (node (node (lf 10000343173) (lf 1008889885857529880) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 139653010145376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007709) (lf 3408159)) (node (node (lf 918820095354028164) (lf 1144000075715313692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1441187619047702584) (lf 8781541966586139164680) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141302345490641) (lf 3318163)) (node (node (lf 100615985488007) (lf 963870381587218476) (lf 100615985488007) (lf 100615985488007)) (node (lf 114912455598217) (lf 129756331606096) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927) (lf 918841536836894748)) (node (node (lf 10773348923200854310916) (lf 7896125296833490157620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15101206729) (lf 1144050111280365750) (lf 12214362166))) (node (node (node (lf 4764917767) (lf 1143997876692058136) (lf 4764917767) (lf 4764917767)) (node (lf 499755) (lf 16846028880) (lf 499755) (lf 499755)) (lf 1826971) (lf 3506477)) (node (node (lf 1543675923) (lf 9372080982320913285148) (lf 1543675923) (lf 1543675923)) (node (lf 13758963909) (lf 8781623033578455236620) (lf 13758963909) (lf 13758963909)) (lf 1925349) (lf 3482023)) (node (node (lf 48932092846103) (lf 14362001452) (lf 48932092846103) (lf 48932092846103)) (node (lf 59928820162629) (lf 17181884534) (lf 59928820162629) (lf 59928820162629)) (lf 139104127590605) (lf 1008895937332641822)) (node (node (lf 1908921) (lf 109963377180726) (lf 1908921) (lf 1908921)) (lf 16443285653) (lf 9445872513900345000124) (lf 1008918473160097859))) (node (node (node (lf 1188989885655097350) (lf 86871887822876) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 2056383) (lf 972885277557686299) (lf 2056383) (lf 2056383)) (lf 1810637) (lf 3350935)) (node (node (lf 10537312403) (lf 100066161770526) (lf 10537312403) (lf 10537312403)) (node (lf 1035945575395639430) (lf 108861718052886) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7852597349) (lf 3383707)) (node (node (lf 1302683) (lf 1008906378532012078) (lf 1302683) (lf 1302683)) (node (lf 130306155323589) (lf 1153035867104346182) (lf 130306155323589) (lf 130306155323589)) (lf 17047609578) (lf 109955995164716)) (node (node (lf 1466419) (lf 1008918473160097856) (lf 1466419) (lf 1466419)) (lf 103366625961301253300994070) (lf 141304291885280) (lf 1144037459110920227)))) (node (node (node (node (lf 1597587) (lf 83567179038744) (lf 1597587) (lf 1597587)) (node (lf 134702859460773) (lf 117661435084876) (lf 134702859460773) (lf 134702859460773)) (lf 14564384969) (lf 3326217)) (node (node (lf 24740957888523) (lf 8264952078723155656732) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362592287) (lf 17180983304) (lf 4362592287) (lf 4362592287)) (lf 17114587351) (lf 3490127)) (node (node (lf 87421443301523) (lf 109955994992684) (lf 87421443301523) (lf 87421443301523)) (node (lf 99135754527527676485877828) (lf 130855037943876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927719) (lf 13087473688)) (node (node (lf 999903581552459926) (lf 1144037459110920238) (lf 999903581552459926) (lf 999903581552459926)) (lf 1712209) (lf 1135041812513980596) (lf 1597486))) (node (node (node (lf 13221601413) (lf 7527082313574408159256) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 1071941932995690510) (lf 35737953558581) (lf 35737953558581)) (lf 778267) (lf 3522847)) (node (node (lf 3154370575) (lf 7896125283639350624284) (lf 3154370575) (lf 3154370575)) (node (lf 175926223011896) (lf 8560262102494514708488) (lf 175926223011896) (lf 175926223011896)) (lf 141302345441489) (lf 3490145)) (node (node (lf 6715326495144419672198) (lf 117653516058668) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8560226109437932765320) (lf 127557845188696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600) (lf 10469531676)) (node (node (lf 10846928735012479320070) (lf 9371909858729212428340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1728659) (lf 1024123) (lf 112155286855744))) (node (node (node (lf 13355786375) (lf 112160387203096) (lf 13355786375) (lf 13355786375)) (node (lf 516123) (lf 16846225512) (lf 516123) (lf 516123)) (lf 9224371956932425629850) (lf 3506479)) (node (node (lf 12013707411) (lf 1008893184392396830) (lf 12013707411) (lf 12013707411)) (node (lf 13758931077) (lf 127552879132686) (lf 13758931077) (lf 13758931077)) (lf 1925351) (lf 3309943)) (node (node (lf 48932092846089) (lf 1135030259721961516) (lf 48932092846089) (lf 48932092846089)) (node (lf 100344827939109294114947140) (lf 7969885260326791331908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 138554371817676) (lf 13087522846)) (node (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (lf 1098997070428668052) (lf 14093884496544902529118) (lf 1135019264605519939))) (node (node (node (lf 10268778631) (lf 918820090991181852) (lf 10268778631) (lf 10268778631)) (node (lf 4362575917) (lf 140753326931995) (lf 4362575917) (lf 4362575917)) (lf 14832738461) (lf 3473729)) (node (node (lf 99516071190661) (lf 963857187447767070) (lf 99516071190661) (lf 99516071190661)) (node (lf 57729259987013) (lf 17181098006) (lf 57729259987013) (lf 57729259987013)) (lf 7852564549) (lf 3506559)) (node (node (lf 10478020865789331144716) (lf 109955995140142) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 130305886822541) (lf 8707908146763358076998) (lf 130305886822541) (lf 130305886822541)) (lf 7449944145) (lf 123156241842220)) (node (node (lf 12282405043) (lf 1008923970718318656) (lf 12282405043) (lf 12282405043)) (lf 135804250415303) (lf 17249059040) (lf 17046986878))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 702645109048705048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579237) (lf 1144037459110920256) (lf 31339638579237) (lf 31339638579237)) (lf 8191327264458147414166) (lf 3260675)) (node (node (lf 13490135177) (lf 810733698323693596) (lf 13490135177) (lf 13490135177)) (node (lf 8389107765) (lf 81372987424776) (lf 8389107765) (lf 8389107765)) (lf 8523620447) (lf 3162439)) (node (node (lf 12147990677) (lf 7896125284738862252062) (lf 12147990677) (lf 12147990677)) (node (lf 57730333745223) (lf 107764488110136) (lf 57730333745223) (lf 57730333745223)) (lf 15638241477) (lf 878288798956634136)) (node (node (lf 990878240020267148) (lf 139646432968750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8707854107422429315212) (lf 1153052360450097232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679251) (lf 1597484))) (node (node (node (lf 2483101701) (lf 10200907800) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 138552156323916) (lf 31339772796967) (lf 31339772796967)) (lf 15101272265) (lf 3424537)) (node (node (lf 10537246859) (lf 8264961085922410414108) (lf 10537246859) (lf 10537246859)) (node (lf 4228243487) (lf 7969876220142187741192) (lf 4228243487) (lf 4228243487)) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 118208171548823) (lf 819754091852234796) (lf 118208171548823) (lf 118208171548823)) (node (lf 119311039013063) (lf 127556637229126) (lf 119311039013063) (lf 119311039013063)) (lf 16577798375) (lf 89620667007004)) (node (node (lf 352291) (lf 918833285130879028) (lf 352291) (lf 352291)) (lf 663625) (lf 113039213249465437307715638) (lf 1008905283517022260))) (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (lf 1827037) (lf 3211559)) (node (node (lf 14026924173) (lf 9298122869240100470812) (lf 14026924173) (lf 14026924173)) (node (lf 1614019) (lf 8781713103371979554824) (lf 1614019) (lf 1614019)) (lf 1153045214430691536) (lf 3211625)) (node (node (lf 7896026205551422750854) (lf 918844280247222316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 630859) (lf 135255500439656) (lf 630859) (lf 630859)) (lf 1941613) (lf 86865915248670)) (node (node (lf 1515687) (lf 139650057355316) (lf 1515687) (lf 1515687)) (lf 14161584277) (lf 2072701) (lf 918844280247222339))) (node (node (node (lf 13355901063) (lf 9298122867041077215256) (lf 13355901063) (lf 13355901063)) (node (lf 1564861) (lf 16509747227) (lf 1564861) (lf 1564861)) (lf 8389369933) (lf 3424567)) (node (node (lf 15944596496403) (lf 918821190502826014) (lf 15944596496403) (lf 15944596496403)) (node (lf 5839052807) (lf 8781695092272004923406) (lf 5839052807) (lf 5839052807)) (lf 1925315) (lf 3375485)) (node (node (lf 972861642219094152) (lf 819754091852234798) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100344827939109294114897932) (lf 8707836088069808390212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523735087) (lf 1144021518340046878)) (node (node (lf 11068532865973856059428) (lf 139650191573046) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48934106587159) (lf 141304358953183) (lf 1135024762163740739)))) (node (node (node (node (lf 1138823) (lf 9297861658262689251352) (lf 1138823) (lf 1138823)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (lf 9076798001593970114710) (lf 3482023)) (node (node (lf 9597722763) (lf 918820090991198236) (lf 9597722763) (lf 9597722763)) (node (lf 12685058205) (lf 107761266884616) (lf 12685058205) (lf 12685058205)) (lf 6376054815) (lf 3375437)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (node (lf 57730333745221) (lf 130854232637496) (lf 57730333745221) (lf 57730333745221)) (lf 16443547845) (lf 83567380529176)) (node (node (lf 1302559) (lf 13690830894) (lf 1302559) (lf 1302559)) (node (lf 7449747471) (lf 9076870059731589120088) (lf 7449747471) (lf 7449747471)) (lf 2007157) (lf 98966985670702))) (node (node (node (lf 4630618117) (lf 83567179055128) (lf 4630618117) (lf 4630618117)) (node (lf 93694038668630720082395158) (lf 138552827412566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1008925627905540248) (lf 3490077)) (node (node (lf 13758472325) (lf 1008892084880932892) (lf 13758472325) (lf 13758472325)) (node (lf 17114325175) (lf 7674737322161552801800) (lf 17114325175) (lf 17114325175)) (lf 1585320401323098192) (lf 3473755)) (node (node (lf 100615985488019) (lf 1135006070465789996) (lf 100615985488019) (lf 100615985488019)) (node (lf 119310502125705) (lf 17181491270) (lf 119310502125705) (lf 119310502125705)) (lf 16040911047) (lf 107212853215260)) (node (node (lf 1400995) (lf 1135006070465888308) (lf 1400995) (lf 1400995)) (lf 6510223433) (lf 140204310323383) (lf 900819985864613942))) (node (node (node (lf 1543626759) (lf 963853888912883736) (lf 1543626759) (lf 1543626759)) (node (lf 101717040857240) (lf 13288824902) (lf 101717040857240) (lf 101717040857240)) (lf 1810587) (lf 3375405)) (node (node (lf 1712269) (lf 9371954881531346681884) (lf 1712269) (lf 1712269)) (node (lf 1613893) (lf 127552744914956) (lf 1613893) (lf 1613893)) (lf 843843) (lf 3375473)) (node (node (lf 48929945346069) (lf 1144024264971190316) (lf 48929945346069) (lf 48929945346069)) (node (lf 13758980235) (lf 135255903092846) (lf 13758980235) (lf 13758980235)) (lf 68726792429645) (lf 900827138461597726)) (node (node (lf 1351817) (lf 1008906378532094006) (lf 1351817) (lf 1351817)) (lf 14564237461) (lf 141304224719085) (lf 1135017070347386952))) (node (node (node (lf 9740205143286557491204) (lf 139648178307096) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2056381) (lf 2097307) (lf 2056381) (lf 2056381)) (lf 15101305037) (lf 3391803)) (node (node (lf 99516071190675) (lf 1144001175226794014) (lf 99516071190675) (lf 99516071190675)) (node (lf 963880284776317062) (lf 8781388850795878055956) (lf 963880284776317062) (lf 963880284776317062)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 237595) (lf 100059853537326) (lf 237595) (lf 237595)) (node (lf 112713566560397) (lf 7969930297422576746566) (lf 112713566560397) (lf 112713566560397)) (lf 8523735087) (lf 100066497314860)) (node (node (lf 61026049777679) (lf 1135017065582231616) (lf 61026049777679) (lf 61026049777679)) (lf 65426781003847) (lf 9445881521099197104318) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 83565971079192) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 138551887888456) (lf 64324987297813) (lf 64324987297813)) (lf 48934106505241) (lf 3178761)) (node (node (lf 13624500363) (lf 1134992876326207516) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 129751499767816) (lf 1564735) (lf 1564735)) (lf 15101321431) (lf 3539277)) (node (node (lf 47832447049751) (lf 98959536537644) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933703852041) (lf 114362363281476) (lf 48933703852041) (lf 48933703852041)) (lf 7047274567) (lf 1008895936929988632)) (node (node (lf 86441664369572064459407374) (lf 1144031961552699438) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12322920481182422974478) (lf 16980549861) (lf 123156241842222))) (node (node (node (lf 13221568645) (lf 10200924184) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 139654889193596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761883) (lf 3440927)) (node (node (lf 1171471) (lf 7527172387765978988572) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 7969930263337716285448) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 123709890961617) (lf 3375457)) (node (node (lf 118208171532423) (lf 12214255660) (lf 118208171532423) (lf 118208171532423)) (node (lf 128107668971721) (lf 130855843250256) (lf 128107668971721) (lf 128107668971721)) (lf 15503777959) (lf 1008895937198424092)) (node (node (lf 10773348927598900822020) (lf 112162266251316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1728595) (lf 1144050111280234678) (lf 13087719478))) (node (node (node (lf 4765048839) (lf 109961363914776) (lf 4765048839) (lf 4765048839)) (node (lf 1007677) (lf 14496235547) (lf 1007677) (lf 1007677)) (lf 1728715) (lf 3359023)) (node (node (lf 5570207763) (lf 86864505962526) (lf 5570207763) (lf 5570207763)) (node (lf 112713432342661) (lf 8781695091172493295628) (lf 112713432342661) (lf 112713432342661)) (lf 1990885) (lf 3178869)) (node (node (lf 31337759285257) (lf 1135024762163740716) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535388872717) (lf 8781623046772594769956) (lf 44535388872717) (lf 44535388872717)) (lf 1135037413930598604) (lf 1008893184392585246)) (node (node (lf 1908873) (lf 7896125297933001785398) (lf 1908873) (lf 1908873)) (lf 1098999269854691524) (lf 9445872513899808129212) (lf 13690830915))) (node (node (node (lf 1188989885655097348) (lf 85764994334748) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9224227824150015983770) (lf 1071965573368102982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2072797) (lf 3375425)) (node (node (lf 86321931657349) (lf 9371765731446508404766) (lf 86321931657349) (lf 86321931657349)) (node (lf 1646665) (lf 114359276273686) (lf 1646665) (lf 1646665)) (lf 7047258181) (lf 3408255)) (node (node (lf 1269907) (lf 12214255662) (lf 1269907) (lf 1269907)) (node (lf 114912724033677) (lf 8560262136579375169606) (lf 114912724033677) (lf 114912724033677)) (lf 17047609574) (lf 112155286855724)) (node (node (lf 3691421747) (lf 13690830912) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215052822) (lf 17249059068) (lf 16912769148)))) (node (node (node (node (lf 7158066364012550996100) (lf 900803493190008856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 9298122895628379537484) (lf 134702322458773) (lf 134702322458773)) (lf 14564384921) (lf 3178765)) (node (node (lf 42333143932939) (lf 98966515908636) (lf 42333143932939) (lf 42333143932939)) (node (lf 8523358271) (lf 8707601867903835865096) (lf 8523358271) (lf 8523358271)) (lf 14967038111) (lf 3539279)) (node (node (lf 100615582834835) (lf 123151745138732) (lf 100615582834835) (lf 100615582834835)) (node (lf 99135164195684672269221896) (lf 135253084520516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7986798663) (lf 1135014318682636312)) (node (node (lf 999903581552459918) (lf 16912449582) (lf 999903581552459918) (lf 999903581552459918)) (lf 5436448841) (lf 2023543) (lf 138546787147822))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813337) (lf 1130534357884059662) (lf 31339772813337) (lf 31339772813337)) (lf 680011) (lf 3178789)) (node (node (lf 10671480971) (lf 112160655638556) (lf 10671480971) (lf 10671480971)) (node (lf 565315) (lf 8707836055084459556872) (lf 565315) (lf 565315)) (lf 1013431976714764496) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 123151745286188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8560262138234951729288) (lf 130856380121176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 13087506460)) (node (node (lf 10847144907794593103878) (lf 123157382692916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134419) (lf 1040507) (lf 112163272884288))) (node (node (node (lf 10134610055) (lf 9298077831044803428376) (lf 10134610055) (lf 10134610055)) (node (lf 1007679) (lf 15838961772) (lf 1007679) (lf 1007679)) (lf 1810525) (lf 3522863)) (node (node (lf 14161191059) (lf 10603560990) (lf 14161191059) (lf 14161191059)) (node (lf 8412634141899923931268) (lf 130851414065166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990887) (lf 3342711)) (node (node (lf 10330428896601853558792) (lf 1144037459110920236) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100344237589254090412032012) (lf 8560181070686570725444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598604) (lf 1134996726899245086)) (node (node (lf 128654337392778) (lf 9371909859828724056118) (lf 128654337392778) (lf 128654337392778)) (lf 1098999269451923604) (lf 14093884496544902529086) (lf 1135019269370642508))) (node (node (node (lf 10268778629) (lf 963856087935975452) (lf 10268778629) (lf 10268778629)) (node (lf 4362575901) (lf 76974940848136) (lf 4362575901) (lf 4362575901)) (lf 16980353181) (lf 3506497)) (node (node (lf 10268876933) (lf 1008893184392560670) (lf 10268876933) (lf 10268876933)) (node (lf 40136939708425) (lf 135250937036836) (lf 40136939708425) (lf 40136939708425)) (lf 7852564517) (lf 3539327)) (node (node (lf 10478164998020038606868) (lf 112155286831150) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8707854109071898132676) (lf 8781695123058330501190) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315726417) (lf 123151745310764)) (node (node (lf 12148170899) (lf 14362001472) (lf 12148170899) (lf 12148170899)) (lf 119311441649815) (lf 17249042656) (lf 17046683715))))) (node (node (node (node (node (lf 1106053) (lf 7379400274593406222360) (lf 1106053) (lf 1106053)) (node (lf 64325255864371) (lf 16912449600) (lf 64325255864371) (lf 64325255864371)) (lf 9076798002144061571222) (lf 3293443)) (node (node (lf 1646729) (lf 819740897712652316) (lf 1646729) (lf 1646729)) (node (lf 4094009373) (lf 90169080578056) (lf 4094009373) (lf 4094009373)) (lf 6510338079) (lf 3211591)) (node (node (lf 12147925125) (lf 112160789856286) (lf 12147925125) (lf 12147925125)) (node (lf 48933166964745) (lf 108863999754296) (lf 48933166964745) (lf 48933166964745)) (lf 16443613413) (lf 83565971005464)) (node (node (lf 990895282651873428) (lf 13422362670) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8707854109071898083468) (lf 8707908156658962727000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986896979) (lf 138549404860460))) (node (node (node (lf 4630585349) (lf 1134990677302935576) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (lf 15101272217) (lf 3375389)) (node (node (lf 13758472331) (lf 100066027552796) (lf 13758472331) (lf 13758472331)) (node (lf 8523341871) (lf 8560172030501967134728) (lf 8523341871) (lf 8523341871)) (lf 1585320401457348696) (lf 3473751)) (node (node (lf 100615582834823) (lf 98960341893164) (lf 100615582834823) (lf 100615582834823)) (node (lf 128107132035271) (lf 129755660517446) (lf 128107132035271) (lf 128107132035271)) (lf 15638257863) (lf 89620667023388)) (node (node (lf 417827) (lf 963869282075672628) (lf 417827) (lf 417827)) (lf 794705) (lf 140204310421719) (lf 12080144436))) (node (node (node (lf 1543577607) (lf 9297978751853001097240) (lf 1543577607) (lf 1543577607)) (node (lf 101717107974297) (lf 13153894427) (lf 101717107974297) (lf 101717107974297)) (lf 1810643) (lf 3260711)) (node (node (lf 1171593) (lf 9371909845535072895004) (lf 1171593) (lf 1171593)) (node (lf 1630403) (lf 9003074032256896827400) (lf 1630403) (lf 1630403)) (lf 843877) (lf 3309929)) (node (node (lf 1253401) (lf 963880277192015916) (lf 1253401) (lf 1253401)) (node (lf 876619) (lf 17181769832) (lf 876619) (lf 876619)) (lf 8389501005) (lf 89620801241118)) (node (node (lf 1368201) (lf 9372080995515052818484) (lf 1368201) (lf 1368201)) (lf 16443482329) (lf 14020088513050675347516) (lf 13422362691))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (node (lf 1548467) (lf 16510050422) (lf 1548467) (lf 1548467)) (lf 6241755165) (lf 3178809)) (node (node (lf 29139004497941) (lf 1008893184392413214) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217821732469624815622) (lf 101165002326036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1925283) (lf 3391869)) (node (node (lf 972878684850667668) (lf 1008905279020367918) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 114912724082885) (lf 8781623064364780814404) (lf 114912724082885) (lf 114912724082885)) (lf 909359) (lf 4496670764)) (node (node (lf 11068532865973856059404) (lf 918844280247222336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426915254343) (lf 141304358953151) (lf 1135024766928781398)))) (node (node (node (node (lf 1204359) (lf 6641539518842936737816) (lf 1204359) (lf 1204359)) (node (lf 64325255864357) (lf 9371864833728054919240) (lf 64325255864357) (lf 64325255864357)) (lf 1777753) (lf 3514795)) (node (node (lf 13624254603) (lf 963856087935991836) (lf 13624254603) (lf 13624254603)) (node (lf 16980091061) (lf 114358336749576) (lf 16980091061) (lf 16980091061)) (lf 1040479) (lf 3391821)) (node (node (lf 47830836387863) (lf 9298167906335885885470) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166948361) (lf 135252279214136) (lf 48933166948361) (lf 48933166948361)) (lf 16443547813) (lf 900803493190197272)) (node (node (lf 10551816850382935736334) (lf 1135019264605519918) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7449665551) (lf 8781713156148537688168) (lf 7449665551) (lf 7449665551)) (lf 13724936101522781798452) (lf 100066497314862))) (node (node (node (lf 2483200005) (lf 918817891967942680) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778333) (lf 3522845)) (node (node (lf 13758603405) (lf 10469507100) (lf 13758603405) (lf 13758603405)) (node (lf 17114325151) (lf 7969885227341442498568) (lf 17114325151) (lf 17114325151)) (lf 123710025179345) (lf 3490139)) (node (node (lf 118208171532435) (lf 1144013269854748716) (lf 118208171532435) (lf 118208171532435)) (node (lf 119311039013061) (lf 118761215164496) (lf 119311039013061) (lf 119311039013061)) (lf 16040911015) (lf 900827138327379996)) (node (node (lf 1466531) (lf 8265042163909842763828) (lf 1466531) (lf 1466531)) (lf 14027432137) (lf 140204310192311) (lf 918834384642531382))) (node (node (node (lf 2617368583) (lf 10201071640) (lf 2617368583) (lf 2617368583)) (node (lf 516157) (lf 16845946950) (lf 516157) (lf 516157)) (lf 1827027) (lf 3391789)) (node (node (lf 1712265) (lf 138548935098396) (lf 1712265) (lf 1712265)) (node (lf 97926681079912863791333380) (lf 130851279847436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 106994141370981130044981282) (lf 3408241)) (node (node (lf 31337759301641) (lf 1008918473160097836) (lf 31337759301641) (lf 31337759301641)) (node (lf 1053954476615417994) (lf 17181818990) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68726792233005) (lf 918821190502998046)) (node (node (lf 1908901) (lf 12214337590) (lf 1908901) (lf 1908901)) (lf 16443449493) (lf 141304224653501) (lf 1144024264971190339))) (node (node (node (lf 1188989884648439812) (lf 9372080980121890029592) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1564851) (lf 2097403) (lf 1564851) (lf 1564851)) (lf 16980386013) (lf 3473723)) (node (node (lf 10268876947) (lf 8264952079822667284510) (lf 10268876947) (lf 10268876947)) (node (lf 1035937878814244998) (lf 8781713109969049321492) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1876069) (lf 3539325)) (node (node (lf 253979) (lf 918834384642424878) (lf 253979) (lf 253979)) (node (lf 130305886871693) (lf 8560226107782356140102) (lf 130305886871693) (lf 130305886871693)) (lf 139654017663206) (lf 100060054863916)) (node (node (lf 11142328850567594852390) (lf 1144024264971190336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 65426780905495) (lf 9408965512754617893054) (lf 1135030262339436640)))) (node (node (node (node (lf 1335435) (lf 810731499300421656) (lf 1335435) (lf 1335435)) (node (lf 93089501971846011145191444) (lf 139651399532616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287234073) (lf 3211529)) (node (node (lf 7453250302387237781643) (lf 1144000075715166236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592311) (lf 130851011411976) (lf 4362592311) (lf 4362592311)) (lf 17114603743) (lf 3359055)) (node (node (lf 84022336846697872777953286) (lf 100059182383148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729796874249) (lf 118760409858116) (lf 57729796874249) (lf 57729796874249)) (lf 7047274535) (lf 10939990040)) (node (node (lf 855771350710796430) (lf 15033172014) (lf 855771350710796430) (lf 855771350710796430)) (lf 12322920488879407054862) (lf 16980549813) (lf 1335342))) (node (node (node (lf 10000375941) (lf 1134990677302951960) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 891797947900542990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778315) (lf 3473695)) (node (node (lf 25840603750411) (lf 7896107269240841109532) (lf 25840603750411) (lf 25840603750411)) (node (lf 175926223028284) (lf 8560226073697495678984) (lf 175926223028284) (lf 175926223028284)) (lf 141302345474265) (lf 3408225)) (node (node (lf 118209782210711) (lf 1144014369366392876) (lf 118209782210711) (lf 118209782210711)) (node (lf 8560262142083443769540) (lf 135253889826896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841) (lf 10469269532)) (node (node (lf 1026919682161262724) (lf 9298077846437966217268) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12470512451469747699730) (lf 1112522164304265398) (lf 1135007169977540662))) (node (node (node (lf 9597689991) (lf 9298059816646293913624) (lf 9597689991) (lf 9597689991)) (node (lf 516147) (lf 14496784472) (lf 516147) (lf 516147)) (lf 1728667) (lf 3408175)) (node (node (lf 3422740499) (lf 86865713922078) (lf 3422740499) (lf 3422740499)) (node (lf 13490495621) (lf 114358739402766) (lf 13490495621) (lf 13490495621)) (lf 1876163) (lf 3195253)) (node (node (lf 48929945329673) (lf 1144031961552699436) (lf 48929945329673) (lf 48929945329673)) (node (lf 59928820162573) (lf 8781695104366632828964) (lf 59928820162573) (lf 59928820162573)) (lf 138554371817700) (lf 10940039198)) (node (node (lf 1044936279761125512) (lf 112162400469046) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 990910679371776148) (lf 9335178535360133824700) (lf 13691805772))) (node (node (node (lf 10268778631) (lf 819740897712635932) (lf 10268778631) (lf 10268778631)) (node (lf 1548349) (lf 1071965571220619334) (lf 1548349) (lf 1548349)) (lf 1810589) (lf 3408193)) (node (node (lf 99516339658901) (lf 900806791725056030) (lf 99516339658901) (lf 99516339658901)) (node (lf 44535120453701) (lf 130851950936086) (lf 44535120453701) (lf 44535120453701)) (lf 7047258149) (lf 3441023)) (node (node (lf 1269899) (lf 1135007169977434158) (lf 1269899) (lf 1269899)) (node (lf 130306960629957) (lf 8707836089169320017990) (lf 130306960629957) (lf 130306960629957)) (lf 7449976937) (lf 112163272884268)) (node (node (lf 3691405331) (lf 1135019264605519936) (lf 3691405331) (lf 3691405331)) (lf 135804250415315) (lf 141304291885280) (lf 16912449603)))) (node (node (node (node (lf 1089541) (lf 918817891967926296) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759972) (lf 9371909871923351961676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622509769) (lf 3277077)) (node (node (lf 24740957888517) (lf 9297969746852769595420) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228309039) (lf 7305658325498614562824) (lf 4228309039) (lf 4228309039)) (lf 17114587295) (lf 3162451)) (node (node (lf 118207768879251) (lf 376876) (lf 118207768879251) (lf 118207768879251)) (node (lf 114912455614661) (lf 17181474884) (lf 114912455614661) (lf 114912455614661)) (lf 7986798631) (lf 734173611149213724)) (node (node (lf 8191210140077751713934) (lf 17046683694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6510223437) (lf 69826975031351) (lf 139646432993326))) (node (node (node (lf 13221666949) (lf 9371756720948718764056) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558553) (lf 9932333076) (lf 35737953558553) (lf 35737953558553)) (lf 1007691) (lf 3195173)) (node (node (lf 10671480967) (lf 9298077833243826683932) (lf 10671480967) (lf 10671480967)) (node (lf 581699) (lf 8781623031379431981064) (lf 581699) (lf 581699)) (lf 1153045214564942040) (lf 3539297)) (node (node (lf 7896026205551489900690) (lf 524332) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8560262142083443769480) (lf 135254426697816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091) (lf 1134992876326379548)) (node (node (lf 10847144912192639614982) (lf 9298167918430513791028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14564352197) (lf 2072827) (lf 1335360))) (node (node (node (lf 11208351879) (lf 9371864807339775852568) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 15973179502) (lf 417835) (lf 417835)) (lf 6510321741) (lf 3391797)) (node (node (lf 14161207443) (lf 1134993975837818910) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 135249460641806) (lf 1630279) (lf 1630279)) (lf 1892547) (lf 3449251)) (node (node (lf 10330573028832560988180) (lf 16912449580) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344827885064449117683724) (lf 8707755023276515573828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138554371768524) (lf 1134993975838007326)) (node (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (lf 1098999269854576788) (lf 14093884496544902398014) (lf 1144026463994478659))) (node (node (node (lf 13490004101) (lf 1008892084880769052) (lf 13490004101) (lf 13490004101)) (node (lf 8389140541) (lf 8707493781512778776584) (lf 8389140541) (lf 8389140541)) (lf 1826911) (lf 3522881)) (node (node (lf 12147957909) (lf 10603724830) (lf 12147957909) (lf 12147957909)) (node (lf 48933703852103) (lf 118758396592166) (lf 48933703852103) (lf 48933703852103)) (lf 6778560549) (lf 734172511369134104)) (node (node (lf 10478164998020038606860) (lf 117653516058670) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8117504253868195217548) (lf 9076870049835984470086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 202317522370664) (lf 123158389325868)) (node (node (lf 12282388627) (lf 1135024762163740736) (lf 12282388627) (lf 12282388627)) (lf 135804116164759) (lf 3162371) (lf 17047249022))))) (node (node (node (node (node (lf 1204357) (lf 7526974227183351070744) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 17046683712) (lf 29140480991253) (lf 29140480991253)) (lf 9076770979996205891734) (lf 3416479)) (node (node (lf 13490135177) (lf 85766202310684) (lf 13490135177) (lf 13490135177)) (node (lf 8389107757) (lf 91268592222216) (lf 8389107757) (lf 8389107757)) (lf 778327) (lf 3293511)) (node (node (lf 6641530511650192507012) (lf 9298077834343338311710) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 57729259986953) (lf 114361557975096) (lf 57729259986953) (lf 57729259986953)) (lf 15906676933) (lf 89620398587928)) (node (node (lf 990895282651873420) (lf 1144024264971190318) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7449747527) (lf 8781695132953935151192) (lf 7449747527) (lf 7449747527)) (lf 16577896691) (lf 138551552344108))) (node (node (node (lf 1409392645) (lf 1143997876691894296) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508503) (lf 123159664394326) (lf 65424767508503) (lf 65424767508503)) (lf 14564270233) (lf 3391773)) (node (node (lf 112710479093899) (lf 918820090991345692) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341855) (lf 8707745983091911983112) (lf 8523341855) (lf 8523341855)) (lf 1585320401457348688) (lf 3359067)) (node (node (lf 118207768879239) (lf 1008905279020367916) (lf 118207768879239) (lf 118207768879239)) (node (lf 114912455614601) (lf 130855172161606) (lf 114912455614601) (lf 114912455614601)) (lf 15638257831) (lf 878300893853155356)) (node (node (lf 1351843) (lf 1008905279020466228) (lf 1351843) (lf 1351843)) (lf 5436448841) (lf 140204310421687) (lf 13087703092))) (node (node (node (lf 2617319431) (lf 900803493190172696) (lf 2617319431) (lf 2617319431)) (node (lf 12416639129) (lf 13154607172) (lf 12416639129) (lf 12416639129)) (lf 1810635) (lf 3309863)) (node (node (lf 1712271) (lf 123155772080156) (lf 1712271) (lf 1712271)) (node (lf 1663171) (lf 9076870015751124008968) (lf 1663171) (lf 1663171)) (lf 942181) (lf 3342697)) (node (node (lf 13745439023113) (lf 13422362668) (lf 13745439023113) (lf 13745439023113)) (node (lf 614411) (lf 135255768875116) (lf 614411) (lf 614411)) (lf 8389500973) (lf 86865915412510)) (node (node (lf 1908903) (lf 918834384642506806) (lf 1908903) (lf 1908903)) (lf 14832836757) (lf 14020088513050675216444) (lf 13423370312))) (node (node (node (lf 1122313) (lf 9371954879332323426328) (lf 1122313) (lf 1122313)) (node (lf 1548459) (lf 16509788278) (lf 1548459) (lf 1548459)) (lf 8389369885) (lf 3211577)) (node (node (lf 10182836929063844724740) (lf 10603577374) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 118210990497927) (lf 118757188632596) (lf 118210990497927) (lf 118210990497927)) (lf 1990851) (lf 3416479)) (node (node (lf 972878684850667656) (lf 12080021550) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 130306155323595) (lf 8707908145663846449220) (lf 130306155323595) (lf 130306155323595)) (lf 8523735147) (lf 98966985670700)) (node (node (lf 90673421238057828838834188) (lf 1008916274136809536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 48934106488855) (lf 9445881521099734106334) (lf 1144031961552699459)))) (node (node (node (node (lf 1335431) (lf 8264852997332330070040) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (lf 53332287348809) (lf 3547567)) (node (node (lf 11476787339) (lf 1008892084880785436) (lf 11476787339) (lf 11476787339)) (node (lf 16980091037) (lf 118756383326216) (lf 16980091037) (lf 16980091037)) (lf 778271) (lf 3457357)) (node (node (lf 47832447000599) (lf 138549069316126) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259970569) (lf 17181376568) (lf 57729259970569) (lf 57729259970569)) (lf 15369543845) (lf 918817891968114712)) (node (node (lf 10551960982613777399830) (lf 1144026463994478638) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12322920488879407054918) (lf 1153056760509939822) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1675403390463279156) (lf 112155286855726))) (node (node (node (lf 4630814725) (lf 963853888912736280) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (lf 761931) (lf 3359007)) (node (node (lf 112710479093893) (lf 1134992876326354972) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047702584) (lf 8560181037701221892104) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141302345490649) (lf 3539291)) (node (node (lf 118209782145171) (lf 100059853537324) (lf 118209782145171) (lf 118209782145171)) (node (lf 128107132035269) (lf 127557308317776) (lf 128107132035269) (lf 128107132035269)) (lf 16577781959) (lf 918820090991370268)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (lf 15101206733) (lf 1144050111280365782) (lf 963877534855512118))) (node (node (node (lf 2617434119) (lf 1134990677303099416) (lf 2617434119) (lf 2617434119)) (node (lf 499763) (lf 13959913552) (lf 499763) (lf 499763)) (lf 1827019) (lf 3457325)) (node (node (lf 114358739894408) (lf 139648446742556) (lf 114358739894408) (lf 114358739894408)) (node (lf 11953940559313576148996) (lf 135249326424076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1892581) (lf 3457393)) (node (node (lf 48929945346057) (lf 13690830892) (lf 48929945346057) (lf 48929945346057)) (node (lf 1679437) (lf 135256305746036) (lf 1679437) (lf 1679437)) (lf 139104127639757) (lf 963857187447791646)) (node (node (lf 1515657) (lf 1144014369366474806) (lf 1515657) (lf 1515657)) (lf 14832672917) (lf 9445872513900345131228) (lf 1144024269602144328))) (node (node (node (lf 9740205143286557491204) (lf 8264852999531353325596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564843) (lf 891820486613844036) (lf 1564843) (lf 1564843)) (lf 15101304989) (lf 3522875)) (node (node (lf 99516339626131) (lf 98966650126366) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466154191170060422) (lf 101165136543766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315726437) (lf 3359103)) (node (node (lf 1286299) (lf 963870381587218478) (lf 1286299) (lf 1286299)) (node (lf 121510062301381) (lf 8781587036667273412678) (lf 121510062301381) (lf 121510062301381)) (lf 16040935654) (lf 13086752812)) (node (node (lf 11142328850567594852366) (lf 963882476215304256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 103367511432038939215151174) (lf 141304359002337) (lf 1135030259721961539)))) (node (node (node (node (lf 1335443) (lf 819738698689380376) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 9372081006510169096264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101272279) (lf 3293449)) (node (node (lf 1155085) (lf 7896017197248293535772) (lf 1155085) (lf 1155085)) (node (lf 4362592303) (lf 135249057988616) (lf 4362592303) (lf 4362592303)) (lf 15101321375) (lf 3457359)) (node (node (lf 84023517546404981246148614) (lf 4295344172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 57730333745161) (lf 127556503011396) (lf 57730333745161) (lf 57730333745161)) (lf 7449927751) (lf 10201096216)) (node (node (lf 999886538786652302) (lf 1135030259721961518) (lf 999886538786652302) (lf 999886538786652302)) (lf 12322920488879407022094) (lf 16443547829) (lf 548910))) (node (node (node (lf 11074117765) (lf 1143997876691910680) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 936833944174329870) (lf 1515577) (lf 1515577)) (lf 1007711) (lf 3490079)) (node (node (lf 2080497675) (lf 109961632350236) (lf 2080497675) (lf 2080497675)) (node (lf 175926223028280) (lf 8781587002582412951560) (lf 175926223028280) (lf 175926223028280)) (lf 141302345474257) (lf 3440993)) (node (node (lf 118209782145159) (lf 112155286831148) (lf 118209782145159) (lf 118209782145159)) (node (lf 7969930299079227113608) (lf 17181573200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1621353597059760200) (lf 10940022812)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 1761491) (lf 1144050110474928310) (lf 109955995164736))) (node (node (node (lf 10134560903) (lf 7896125281440327368728) (lf 10134560903) (lf 10134560903)) (node (lf 516139) (lf 15570526312) (lf 516139) (lf 516139)) (lf 1663131) (lf 3457327)) (node (node (lf 10134659219) (lf 918821190502809630) (lf 10134659219) (lf 10134659219)) (node (lf 15369609413) (lf 118756785979406) (lf 15369609413) (lf 15369609413)) (lf 1876131) (lf 3277173)) (node (node (lf 48932092846101) (lf 15033172012) (lf 48932092846101) (lf 48932092846101)) (node (lf 59928551661581) (lf 1153056756886061112) (lf 59928551661581) (lf 59928551661581)) (lf 130307833233612) (lf 10603749406)) (node (node (lf 1400875) (lf 9298077847537477845046) (lf 1400875) (lf 1400875)) (lf 1098999269854691476) (lf 2089087) (lf 1135019267223158860))) (node (node (node (lf 13490004103) (lf 85766202294300) (lf 13490004103) (lf 13490004103)) (node (lf 4362575925) (lf 1130533262801600592) (lf 4362575925) (lf 4362575925)) (lf 16980353229) (lf 3440961)) (node (node (lf 10537345173) (lf 918821190502973470) (lf 10537345173) (lf 10537345173)) (node (lf 48933166964805) (lf 135249997512726) (lf 48933166964805) (lf 48933166964805)) (lf 7315693605) (lf 3473791)) (node (node (lf 1286173) (lf 1144014369366392878) (lf 1286173) (lf 1286173)) (node (lf 121509793800333) (lf 8781623065464292442182) (lf 121509793800333) (lf 121509793800333)) (lf 7449976913) (lf 123151745122339)) (node (node (lf 7717969971) (lf 1144026463994478656) (lf 7717969971) (lf 7717969971)) (lf 122610110881991) (lf 141304291885280) (lf 16913031292)))) (node (node (node (node (lf 872488965) (lf 963853888912719896) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424759956) (lf 123158993305676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622509721) (lf 3162391)) (node (node (lf 42334217805837) (lf 7527091322972686172188) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 8707691939896383438856) (lf 4228309023) (lf 4228309023)) (lf 1144037465621446814) (lf 3293523)) (node (node (lf 87421443301511) (lf 138546786975788) (lf 87421443301511) (lf 87421443301511)) (node (lf 119310502125765) (lf 114362497499206) (lf 119310502125765) (lf 119310502125765)) (lf 6912794663) (lf 711654507528044572)) (node (node (lf 303139) (lf 1144052852273938478) (lf 303139) (lf 303139)) (lf 663629) (lf 13798732086116386258998) (lf 900818886352986164))) (node (node (node (lf 13221798021) (lf 7527091320773662916632) (lf 13221798021) (lf 13221798021)) (node (lf 35737953542169) (lf 10403102742) (lf 35737953542169) (lf 35737953542169)) (lf 614427) (lf 3260709)) (node (node (lf 86871016292486) (lf 8265105201110486532124) (lf 86871016292486) (lf 86871016292486)) (node (lf 614467) (lf 8707908112678497615880) (lf 614467) (lf 614467)) (lf 1153045214564942032) (lf 3309923)) (node (node (lf 7896026202252887867526) (lf 138546787123244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8560262142083443753096) (lf 17181638744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819) (lf 1144000075715338268)) (node (node (lf 1035927981061849222) (lf 9371954894725486215220) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16443449555) (lf 2089211) (lf 548928))) (node (node (node (lf 13355835527) (lf 8265105198911463276568) (lf 13355835527) (lf 13355835527)) (node (lf 1007667) (lf 15972917358) (lf 1007667) (lf 1007667)) (lf 8389402717) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 1144001175226777630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5839069255) (lf 17181032462) (lf 5839069255) (lf 5839069255)) (lf 1892515) (lf 3187075)) (node (node (lf 101715094446217) (lf 17046683692) (lf 101715094446217) (lf 101715094446217)) (node (lf 100344827939109294114947084) (lf 8781541999571487998020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999) (lf 1135014319085289502)) (node (node (lf 59926403915789) (lf 9371954895824997842998) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 14093884496544365527102) (lf 14362001475))) (node (node (node (lf 13490004101) (lf 10469343260) (lf 13490004101) (lf 13490004101)) (node (lf 4094074925) (lf 78074452492296) (lf 4094074925) (lf 4094074925)) (lf 6510338135) (lf 3547567)) (node (node (lf 99516339626117) (lf 1144001175226941470) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729796874311) (lf 127554489745446) (lf 57729796874311) (lf 57729796874311)) (lf 15906709733) (lf 878287699444989976)) (node (node (lf 85837127663780156267462668) (lf 123151745286190) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8707800064226900869260) (lf 8560262142076933308496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317522370640) (lf 1335340)) (node (node (lf 8929043885775664726162) (lf 1144031961552699456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116066455) (lf 3195139) (lf 702645107706527768))))))
set_option maxRecDepth 524288 in
private def p19272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b40ff419782e2065a0cec171033906560b881948bab16f42ea4bc585122f1216dc2c305b519a6297866898630aac6184c378b7e30da5f9c06517e5303e1618c0e86e70dcc16d4c65876e1002627c119003506f628a81a117ea06f202cc0590ce314ac60343778a0e0dda324c6710c9130862418c2097eb313c29b46838d061b7c309806a8c33011c29b86190d0d2b9e5ea82ae879f01945fa43c3879e0f0a36cc1a103d606ea167c2bb059d08be2788536837f06840de406180c206a411781be8d0f00840aa806e8c9b023422c46198c9a1862194c06306510f061e084588cd30b1403183ff05dd191602786448c3f1bc4334826087bb13842b743d987b211141ee45a388ea060a28dc453089e10021bcc6df0c3d0dde161803906ed0ca629282c506522b9a1bbc37905b50dae1bb836b08b10fb60248c6480e7146c15e8c5f07da1a1c2d186b10db101c629d8556800301c4000807298d30aec01282ce8b4314ec2b7459f8b4213242cf4c678342147c0de45218a4215ba632c2bd0a360f941724c63855a12740cc46c98d8a14da320c225041e190436444f989de14da204c2bb09f20b3a203c407089a1022600c065180131861db840498bf146c1f682e4987b2edc02486c500de185e35886169613067c61e46c983421b22573c3fb05dd1b2628a804f03790ba616282e88c8b06840688149044a06f408b86450c431b2431042ed80be0bb2572c469092612ea4d5c12309361012495c0f708ea0f5a492c14113560a1c492414184fa09dc13c892a827b04f45728155161104f60a9815915cd00360a0800d0279317614c8485186915762348423097515662ae84d10ab1316e13582630bde17aa62cc6e90c9f1b443274c57897612542f984c0976f144c29b46e583b207ba287c50f03690f0e1e1845884d307bc37286e70ca9066e1348263092e066a363c1ef0b762eda326c6710d8d14c6298864c98a7141c5ef41b1833e00a40ef81b08b6f2f5c139858903fd16ce2d984db0b6d14c637386f281bb05c406e8458898703c462941bf8a6206fa260c4c30886130262ac6fb0cdf098433f866e8dbb08b437a86638dba198a629c475056d061e0b781868dc3125c25d46d58dc21b52628c2bd00a60b9236bc6c90dad18f6036863d0dc21852627cbbd0d8131360368c4b8d061b7c3094bad8b722eb2624c2970561311e13e85c4859b0aec1664c458dbe1a0a621c19f036117162dc85c4988316e414185c4987f0aec2798309059930f610584f5005a06ca332c4f3061614da320c2410c821b7c3324c3b8b2a174261cc34308ba0d6a61bc49d055a17aa5e0c2a9178130d661384a4986711c4168837c986316fc24c85ad0bd130be0b6829f0216063a616c16d054602e40c84c17852e305a2c8c5930b2213aa615c2870a9a1722614c4a7184f0ad41b1c6b90d7619ea0ccc17103310d761ae842f06c5309623185451759308e30486328ba711dc2e946018b7a17442e985870a0a13aa2ffc0030c0217fa178c06305e1308625385df183f2e8c35946238dba188a178c2c507fe14bc1784c1d89ea06c20bac2c502e9306e2388380983307e41184c1784fa0ad210cc50b007e08640da4667981a199a60ac279173d17b62df85ec98270edc22c4c118642302a51dcc110a6d28e651d8a3908b1304660686c2981f143c01f82da981b1b8431e4c0b8a4a301a0bac3fb06460bba04ac17501290bae16282ea980f0b141764c01858a301a317cc010c5d30261c88bb98c1618d234bcbb90d2d301e29982ec980b06a40df4c03890211841c884a70d2b1a54600c6f10d652ffe08080f100352ff607680fb0035061623a818497f711c41ea4bf9858a0bc25fbc6a3094d2fd6162853305e12fce0d48533037d2fc61db83da97df192c5f6c6f10d291876364861c97d716f42e946818dc21a025f4c6270d69182e305869697cf1b9c32646a397561ad2304c6090d452f860b7847b17c12f9629b8be38d021b843614be1851e061a5efc53b0aa91bbe377857e8a47148c29c4bdd899e16c25edc60d0dd51bbe37786f10d951b3e30586ce979b0a145e64bd997461b8a2ecc5bb091a15842ec4bd7835606b41394b9f8b7615845cf4bc58b722f125e4c29517912f5633a86278dce189a5e9c61105612f4613e82791291037606e81988cbb1b9c32e4bcf858e0b2422c4bcd88ce151c2e44ba182d6119c0bd4611975619d2303c5b9050e151c2bf86cb0d9a184430386950dca17242168ba097970a2c07a82b6979307cc1164bc7848e059a5e2c4670b8d2f0e07e8168978305c40908198977f140429c4bbd8dbe190256dc0b915b515ce315824c8ae315c426c857295b7159456d4bbb8df619f6158860f8c1e19f232dc60f0cb52ede5db85de97731b4437b4079848e01e40928166976f1bdc32bc6d10cad2ed64e88239135d194e37886529767035c00d4bb182e2066a5d7c3b707ad2eb62bf85c90d9a2eae37386e4975319cc5d3c6f10c5d2e9637c86378d7618da5d1c6f10ddd2e862178394973f0a6c24685df173b0ad4315c6ef0de219ca306c60d0c552e6e1d28b998902129a0c2c16f01ee061215cc4e109b205c40cc8123024216d215bc16f0309093615c824d056d2e5e0b5846104f605ea5cac16d090a0a640c74b93810e05a2255c5650b0112a6255842d09512e4611e8295056d) (ReplayFast.packedGroup 6 0x19d415744558c9e19e2225c45708a2112c22a8a3714720e1c51a4507829e0f9c62543318a0e00cc1988d6094af295c52345218a76148227fc4ff197e155a10dc03b04350fb60248c4d07d9359e30a806880e3141c1b8807085cb01241724d6585860b1419d4d638a0e3582341c6830d7135861b882da9abf0c8c3384a5794960be452b4d5d85320aca357c473051a1aba6adc09f02f917062e0853f08b109ae23a80910116116413581869ab311846604d5797c200d468e4d55825a04cc00d4d53890616ec0b584610cd914361db841907a9086e10d850c9aa30b0c163837a9a9f117465d4d4d8552126c09a81989a9711fc24189fe9a930cfc19b852517f1351e15481210329351624d8123032d350e24d812303313506152856b0d8d34fe1548131032934f631784a89a77064469cc62f094934de20d8d2a99eb16e467a4d358a7a0d322e8c28f0ba1341623d8d049a3b11ec68e4d3384f2341a286c50d036903d623d80f49a6312642f44d2f81ee168a685c28b1a151ac622e8cd50d6134b604b80ce99eb33d42e44d2b81ee0f5267fc54719fd34a62a48d27873e33fa692c6f50bb903d607a8d1c9a4702b45f04d1f84f2347a690c46d092a17bc25f4d1f856219cc5d18ce49a3b0a3c15b4d1b815a060a68cc493083e12ea68bc3bb01bd34560ec8549013e0792689c1d9017207ba688c5631a1f0a9c24885de9a1b02040674d0b81ea0602377c3a90ddd342605c865b83de196c1ca458988c617220d0c1d9034103662c480d88c97187c32581e28c6f07bc103c6370cb105fe103817e994f11a46534d0783b20792682c28f17d5340e23186b09a030a3c0c24cff8536158424686ee99fb0a6c2ee4ce5891a339267dc3af08d612ea67cc48f054e339267bc1f9043d33d634e86ea99e72f4c2e34cf1856233be30885c899db328c1ac4ceb892a17bc25e4ce99746177a673c3b901bd33962b085de99c7123c05c81928b031b3c2c04ce1876e100a66fc493083e12f266ec3430729336e61d838099b303f410f4cd78ac61bba66ac6eb0d52128a377c6ef0bbd334e5dc839499a3125c5e04ccf98b2078a666c65703d9332e5d28190999314bc1744cc78d2e0e3a662c48d068632f2661c56b0bbd3306072817a997f136429c4cbd8bbe1a5c1ca4cbb86860d7a65cc0e107a932de08182b6996b1a4437c4cb38d3a1be2658c2df16f932be1df8458995b16742ee4cab83e6187a653c493194d32a621284690979329e20b84bc8cb7196c34d4ca58d1e18a2651c6910dd532861eb83d3007a307264fc46f030d327603182ea9897011c182851f00de312c1724c9b8cce08341204bb380b62eca644c51f0375036606c81fe8cab011c03644cb8c0619540f743dd80be19c20dcc5150a6d068630f864b03c9045626d83dc816b184c1bc8bbd0c2a0684644822501a2132c0dc80b50229326635083ee992f00840a986be8a8315040d54c95804a01ba00fc01f00d9324e00f804300d932461fd831f0dbd323e362861700d9039e07381b28d93185c364437382b2000201cc503065e00e41b946a786be1a3c3534c8d80ca3042333c20d0ccd322e0318c0a864b1494192466789f606ca30ec1f90465186e00f80688483199c12040e78c3a039a2fec51903750c9619282ec814317f430d80a09913013c11281be8cc319843614c8781fa2eba642c11d01bd320e22684ba99031454343cb0909ea28ea330cc0d0365187630e863e878f180c330822c870b011c343437f86fe111c1c243c1878e0f0208ac0d10292045261fc4a50cda1ad21a8c351187d31fe155827298fb189c5cb4c7b84ce061a63cc52b17f131de1568c75893a2ec2639c4f30a6d0d4e015835298e3140c16d4c6f85520652636c1fb01bd31ae23c818298bf0f5461ec45306f930ee22784ba9873125c0cb4c2b893a0672612cba7031d0d4e1a98c3e983b141c16d4bcd8146006a5e4c49717611bc6237828b030d1b9e23781828dbf14cc17746d18a4a0bba05ac0b50bfd1afe1838c3c8d7716e4612407380a201ca1b9c2c306e51ae615e8c5e833f067c60e46b18b7230aa357c5bd18751ab61ce8c3882f705ac0bd418d82da06320c8c16d032106ce0cf81b282fb05ac0be417f82d605fa0bcc16b02f11aae11c8bc8832705b40c9418f82da063a0dcc1a103710b9615e82e4837706840dd45db8b76176a2f0c5bb0bc117762dd85dc8cff16e45e645c78b72171a2e4c5b90b91177e2dd85de8c7319fc31c462d8cfe18b234ec6bb0d391aa635d86b88d331aec34c46918d761a42335c6b10cd5181635886048d1f1b44347466d8dce19b2301c6e70c051a36373868c8d3f1bc434f465f8de2197a1dac6df076917f636f85fc899b1afc26644418d5e1102353c6ab08811a7e35384408d3b1ab4220466d8d5211021dac69d076919ae34f83b484c319b413046038cd60982001c603000517f62fe80028c0b181400145a382de168a633c52b05d1316e23786e095cb105c5724c2d80a6319a1f6c30507d90bb616282ec8a1f069c28741b189ee06c22e9c49518b508662de85d283b7123c6164175834e08620b9c06302e9037e0b980de835706ac0ed45e78b7e179a2f4c5bf0bd117ae2df85ea869b0b1c1a6418182de06020c1c16f030506260b78188836b069c0da45d18b7a17422e7c5bd0b9d0bbe16282ee83ff)) (q (ReplayFast.packedGroup 6 0x7ec6424e3985320ad2657c45f08c2117445e486190c2104420a8a0e878b0f1465746699b220ab433481989b4b27cc49e8c8911592dfe01a8da496d7189c6444ab396d62dfc1838ab29c6f08dc159488184f609e413e88808c5f18bc0c74d39890a34e40c74c7f8b7e07e463f4e358d0231a2719c45f08ba241a3c2c27904fa1e12718c45f08ba27d2717cba7185d38b6145816f1b1f2f5c6c782729c571aa42534e298c2209326e9c27d1ba63722615c0ad1855389e24282991c4b129c31781909a77121414c8d3a90c32184207885287df11fc1f74629882227ea009c00b00250636151816d031914c66448bd51bd9086615682188457341c2988cc083d3027c2a48628831b2e9c32f861f031a07a41154e2383e6384206cc0d904e532de23a8cb69c4311d41ea421982e216fc5eb821890df05ac0b6886e9c3f02cc6a3418388f203cc0c14bbb9776310270ec6111891178615085e09c37126c63045c584fe077410682030b89386604b8be09c2f09dc10b4183815e060a70ac965047225c2709c27d0b9138460ec827f0c05383e5f386030412078a6ddc547050e2eac51084330b9128860ec82870b722f9c30182031b7525364a68a210a9225624a6c5451299383611f8d9d1921382e216817a99570a746554def853637ba704c27b173d178624485e09c030a247004e07847e2b9c6484e018de61bec107867c9b97083c6e5425d84ba07c47004e058ac215944cc46dd821e1b726f1c5430afd16c614a829b13bd161e2c385b09b8f0aac6e34d5b8552378a314cd070c52356a107c289041d380e04782729c0308c40db81ec83c3097410181e09bff30dc6b982b918951b76150859d0dba31022e2c66f0dda17125d0cbfb08a630ca107c62717562e841078bc49bfb133c2cc4dfb85423392280c5010b3137e614d8ce49bef09e40f14b578b662d5a6fac28d0b2a11cc2ea4a39854e28e26d5cdab140137ce14a82ae89c3138426c85b49be310641db8bfb85a22fea6f7cbbb0bbd3776367857c98b331642e24ccb9a1e0a9c2488cca83cf31640f345e18b3a1782609c3b7083211c416883d2826304c4095801a8a8311c4609408f811e1502699cd331bd9086623b82190a9e37726f6c279056937ae15482308c6f076431b4de982ba038468e41d7843a09cc0d781d703c5079631481e49b7b0a943298dbc9bcf0a6c15a423383f208ca6f2c5b51b21378e24d8135033918de2b286369bc3183437c4ddf893a2f3a65ec48d197937762de8d73186e12742948dc09bb70a245d04dbf854e12446df8d0e971f15845a640578ad62e3a02ac05700a9375604b8dd49bb3066402d8bb09baf2e8c620444d889a06626eac60d17a5374e6b886ec9ba312246604233826a08ca0c4c4750311373e14b89949b9b0a5411e82b290bf353442f4dcb8cea305a6e4c27d0b8d371e2d685ec9b8b09ec13c887c9b87150c0f24d3388aa34ca6e0cbcf0c01364e2ca8d92998712346614dbf974a063a348cbdb17a50d76348835c9b7b08a40f64c4f823e313a6ddc54703b2078a63ac2ad016631d26dcc11919cd36de5d4818e9b6b106c1db892a9b672eac2e4464f88ce0a240bd8bdb178918a632786289b631a6433d4daf893a2f026d6c0ef01fe006a6d5c9dd047a21926d4cbd50569365e2388d969b4f2ea415a48e5852e0a644724da581d6006a6d1c19901ba04fa6d0c6cf0cf11df63bc877d09d525362a3894c9b1f07ec00d45818b0219e26a7c47105a2353c1e9463783b60a8c31b45ab8b56363a6cfc349069606aa6cdc2971b3536765ea824c9b370a544b84d99946a30ba009c013027d015602a83749b2f0b441bd4d95811e06aa6c9c2d1084e0f626c8c49d055a17b20c4c1030311363e2d384ea9aff11d46bf4d2b884e34aa6c6c48b0321362e14c81909ae3183c15a4d6d8c9e34ca36fc28b0dbd353e229837a8b1315142c44d378ca619ca675c28b056d02d602780b499af0a9466b4c218b763082167c2f9059d09ae0b7826a87db0c141f64cc1854a330a27dc4fb1ad9112e1cc844a996f0edc69b4cad873a353a648c28119810e1618b83848cd70b0433543b585820ed2320c1490c8132261428d5a8bbb12442ee4c41854232b25e9c2891ae1014e0298c888dbf11d465b46b988da33aa2e8c0631921014602886b88a132f4c62040378a1200da287c47b0ba1019603286de807f00fc2874d89854e2e9c5d184910bba063c2cd81090809361e22e8d858752129a6adc4651ab5360e24b84250979360623282b317aa356a6bfc2b7030e022c5ff45dd854e1772656c489195935f624184a49af702b46974d7982162e522edc47f08c2129221cc3a51ae908a65d185df0bb610e4114861e9aef122c086818e9aeb10442544d73893a0ab42f44d7188ce05f2615c479030d0dd61568c2a806f00dc0da436986d20dd422c42cf89e62edc01286c30d020b3a6b7c02309ea1afa27ec02f09fa0b3a6b6c213036535ae11281bc9ad3016c05f4a55948e295417b8a4a9ac700bc27e8c42865f0cbc6b143798c760de408b42cd89e60b326b0c5ad0815303e18e8d6286e30c741b84bf797ee17221b8c371181d08d62d68234997f14b42d04c4b8a5215ba073c4fb0426039a31ec63d188529ce04b8399019d28e62488190946f119c14485c8946b2ea4159444b88960e2c1c48a7288af) (ReplayFast.packedGroup 6 0x346e5b586b499fb126416282c90252358260fc171183d33ce0b78479179d332e072815c99771c6420887e0983f16fc6ef41ff83fe380a5edc39f19752d6e05681888b330a3c2cc4b5985860b247104b3188ea0f6a591c49908152c5e1568d42962b11e468d421f851a087a552c47307b52a8e13e8cf295170b0c164847307a929862de816f08f62f3a52ecbd502f51f3e13e8dcc8f9712041ce86b08e970b145958bdb05f22d122b6cbe9095112c614d8c34895f120c67e4451983e128a19ac33509ba135416282c308a214e221ac4350fed11461d88e9c866b0b14161845107620cd2228c3e709c613743e585bd08da1ae43e7856d0ac211445a68a5d096111461f387cf0ac2138c26e856d0dc212ec228874b095e2cca3e5c3e707061f2a3bac5450a8e1dd22a9c7c707cf0f9c066855294ab053411387088aa70b0c162855317b6292e5ac8305062e0c345ad473189321162396c2f706062a922a9c2c3058a0bcc26e84d50aa6390429c8ab88aa7135426e82f3058a1cb417b85528e5b135426e82f305862a8c1628aa1060614e4552462f86162aba2a9c30b0a722aba14fc485053e18ba21ac3570e750e0e1ab85c309c6135421a838308d611bc2a987310a8a0e7c598438386ae170c1c184350e5a3a542f94a478ac22cca3a5ce950f9e138c26e82c50ada1584593472d966e0b14595838309c6137439d846f1d2a15b425bc387169912be3e7874b07120e1c665443587620bd41ab83830e5a11bc74a87cf09c6137421a84b10ada2e3a21ac3b105ea0d5c1c1872d08de3a543e784e309ba15b42b08a60870705bc39d42f5858a0b0c17a4357858a0b0c21a835705eb0e0c25b84af14aa292c17a8a4e896f0b1452682f917b62962257ca47058e0b2425883e7095e12d422c43e7858a2f6c1f344b1858e0b2425884b708b1291e1c182c51656395417b8a4f167d0e0e74882c50586292458e8b11148e0bf474d8b1486af0d5c16182c5162210d47378bdb162e0c1c54580cd16250d5e21a8e6f17b60d5c17c82fb152203345974357886a0b147378bdb16460c2c5908a4d0586295c16383570b160f1423e8e670fd50d5e21a82c51cde2f6c591830b0fd612a435a862706ae2f4c3ea8097070539be21a8e6f1d270b141618e9316220bfc58b4e9385ea0c245914e6f97b610d272ac2c505862c7417a8b2a97b70bcc26e84d50a710e0e16382c3059211c41ed838301c2150c5ed8dda973339546444a6b834606943014a5188ce33b451b4a4f94d6293c5288e9b166d10d63e38435084639ba21ac7eb1d26119c5cc84350faa1f1c16186b50c4e2eac5e98a37012e150c1d6837e886b10d474f86b506af189c5d58bd306ae28da74fce9308ce2e6221ace9305862c4c7498e910fd61f1c1d687d50512119c5fb85890a8a10d46764e919d3e3a4416184b1096e29245238bce9d3f0b0c5894e939d261f1a74dc4b5095e2f3a749ce9f1d26108c3f54e93873a3a4c1cc8bab146e0b0c3138e9b17a53a4e35a8e931d3e103423387eb1d4712042524e9387323a4c3ea4ea185360aca74fc39905860b1474ec085066d3a4e2358e929d37025c2a1837f0fa93a661ce87d497b72f6c51b4e6f85860b242348e6f07aa3a5e2c580e10c9d39be16182c91cdd3a562df8495179d29ae25c8a6b097212b42598a6d179d3a4e16382c31aa20df42a18691812e1a4451b4e9185862c7226cc4cf09b2155a66cc043062a01b231ec049004618f2341c0450d052ce62ca8cd895e30a1c2a3845f0b910f9e7488b39165a0bfc59043e587ca2bc41f48b2887cb0f9c1f28af69d233a445978303163d3a4618882fd16453a3e23484ba97c71ad45cd46658b7a16fc2f9440988122f8c3324e8d8a8a151c4a74e8b809200840a9806e9d1300940364e87808a053464a4e85804a0d42741cbb513d131a6279830f18d13a062b08986992b0c3c64a4e7f87f632725fbc3a90a8a2fda61ecc3d07b5063614c827703e60abc0c686729cfb0a5c15a825103dd39ee2b18c209cf30a642428c288c6f02e431b4e77850e151c5fb4e758992163a739c0ad06fd3146011806c8a3f147c6284e719b522e5a715ce2b19f939be23483d29cdb114c22383d29cd711c41e9450984ee151c2844e6982160a7c69c4baf88d2105c5d74e6788ce128c3518bc49ccb07cc36e4cd983f2091466c4e6384fa151c6778dec9cc314941744e5f983e12a272ec5510b261752669c0b919a531562dd81d918aa33026dcc28102f5364e07e8d929a5711d4695493f84f624fa6c1c0ed1b71330e1528cc289f711a46c1402d805a13ea6acc2811ab108a6150822899eb09f467a4bf788be2fda4b5c2a112d533a62418ce909490bbe1fd82ee9cb70a6c14b829512ed3966411841112a137866f08b96927f0a1449f4db384fa36ca72bc00b000a02c20fdc0eb03f539565ed8d029ca70a646bb4e518d6a129a177c06305dd18be31784a69c7f2d6471f4e4f84f630a271fcaa31c7e2ae2726c28d0ba938ae71586f899d333a43594e4b86c60932724c47b0ba9391e213833c9c8b0a6c610493f851224fa0c4c28b0311390e6d682b696c309ec0be4b5996b22d8417d8b729c832d645518e3f85f22ab25acc307061e2d626f3c27d1bcd07ee1dd81fa9c7b16744fd4e3b975237b26c0c27b04f221fa642c2851b0102ae055801a83f7))) (q (q (ReplayFast.packedGroup 6 0x125c14782b7193e355c5e48199011600421e2c52917d614ec1e244eb81ca08fc6ce817889cf010c30d40dd8b7e0ab406e44dd8926319226ac46b075e12fa263c11b024a01ca25bc53d011a0d32008c011176512d60088e42896700446c744b1802238b2256c01116fd127e0088dac82630044098444b8022313a224c0110b5510d60088d7e884300446aa441d80222ff21f6c01117fd0f9e0088590878b0044300438d802213aa00dc01100350e0e28a804709ea008c1c181bf071a01bc11d866103710e3627a86c88707145427a8bf48143009c06880a086f713c473a822e86af08e46f942c9808e3142162c66514d90b0e2b28561132505de2b28e8081b7036c06e8263056d02ae6d4817c814b08fc7204087876e105c1e94073802202940554051802202a45e6401180a20d5c0bb87eb00221f84039867b0d52176c254873b1af63a62039c7c100e61d643ba878280a3004420d82c9058a014424c840302120d5c0bb87eb00e61f04161808707aa116c3ac82991a71021e008807301fa021c3ac435780e61d64206801106ae1cec07b8b5886af05dc3f584850f821034230835706f603845cb86270d6a3a4c253437b881a2a2c3fb408782ee1fac3e082c9058a014424c840302122e5431986630802166c0088cfd0586021c65b837a810f05dc3f587c105920b140288499080604245ca8ba70d6619cc0088cfd090a0a641f3846104f6129c1598399010e2ed21bdc7c10e4e1aac3944335874a12a2028c33500a2004420d855286c7330c5d281da866b01cc3ac87e100a205dc3f587c100221f1c20783351a76118422e873b1af61f5219ac0b90f3101460bb87eb00220b0c164805108c234ac39d405182ee1fac3e087fd00e61d8c0288399094e1acc17acba31bf101463e081770fd601cc0088087081a108417a80511a761d62028c1770bf21fac74c805085eb1ff40bb87eb1afa1af4307807305ea0dec24f8cf30e750bd63e087fd0536399a0bbc3c505ea1f1a039c01100e61fac212833480e7128403987fd06c616f40b88473179e11f43e0838304f611840bb84b086c70d8c21a438386c61cea0bbc3630e7610340bb84350f82128403987fd053609ec54580e11ce10d8e36f801109aa139c0c285990f0d0cee14d84830667117c72a42f98bf21aba163c4611afa0d8c00c413998fa1ad2039ce6f186e1dbc60f406d84ee08fc15940519cde0b145b8838d1705012624a85e6802300443e380490fd60cd426e801109aa14e416282c305f21ebc52b84b3095a2f3a024c4dd0022135429c84a100920f9c21583e7058a0b0c3a582f914ae17e42fd8499058d012600887c6803309ec75040118022006419a8e6f083a0b140288a4f009217cc2de8e9b018a112a024c335096a17bc024405180320cd42248a4e80930e0c74a401980221fac06683a51cde0b145998b1f018a12da008c3c50e56004400c8a4d0b7e178c2fd8049148611cc5e740498f821fac2fd85e314c21c6411e873b0f6611842d68cbb1d461f843598ba71ca61d642398c1e803300441e282f309ba139c2d783df0bf239bc16282c3169a2c745958a990a2e00940248c4d05c9004600c872b078a0bcc09c8011058a0b0c3d4805100da0cea028c33307da2cfa00cc72b078a0bcc09c85f90023088473782c50032004416185d71b220aac2f68499027618742ad868316062c145448aef00a201cc34284c71c691a0e38c87c1047e1e9a2adc019002204ec2ad8af682730f143958e6f003200443418b51152e2c342fc8d9102722bdc51f814d0e221c243814683878a39bc162801900220b243418139027e126c6c8840100da1ea62fc8a5880db0f1417982c505860ccc2fc8b1d16562a64012806c8d070f143f5872b0d061f942fc83991cde36442408719147e32ec25486b3174e1ea43ac4a3f858a0b2459147e595f22a6452a8b0e8d070f1439582f31d220b141618b1f16262a345798b07004a053434146ff870e2cd21e2c42306690e0e00c801102e205bc09d86ff07060f143f28a3e94b3112459b406d80920b0c03686150d022c746348b448e571cac526ce6f058a2d345958387166e0e340638ade8e570b14161872b0fd60ec40e883388e57293425085fb081a08dc16282c303a20ce41cc83ad09521ad435e86270c1e032c1268be10e5529360e88d6494930a9c6bb84111a791f6e2418cc08e430a9473d471b96022d2c0f58adc8dff1bfc1ab871a8ab71c643ac810d0fc1138e1528c54896f0e3456a44499cde0b1425b8b2a86f711242de84e309aa15546a884e30b7a13542ad844906f61c8453b47bb97b2340a3c3c2c3059203dc598456d8ada35623bac2991bd91dbe23985fa8ebf08dc30e472b8e561dbc64487ba8e431dd43c385490fb50be616282c314b2292417c8a4c878b1d7c39042c7858e0b0c16483c1078a2a920f4c28503d11d8e24184850ec5021e16282c3010d3a4e19a8e91874a1faa043c087066d39be27184dd0add0fb616282c316a22a6458e8b2b004a0fb2733c27b0569395613e8c349c83394c5d48d5c965f104461a47e5821a1f923d7ce93058a0b0c5898b1f05f22cba3d4cc2f0f5e0a643d4437b858e0b0c1cc837b1d311ebe6178d770f5d1c2608987089c43118413d8e789c07117c13e8e788e970b0c3a58b1c8ebf0d5c3af4ddf85be0e3a6b0c3630565) (ReplayFast.packedGroup 6 0x2c340108b0d00ba00341e88b4f09e2298c5338515039e2a5c011804700ca2cf40dc81bd0d861b043628c0d177a185c0cf81b3037601bc1048211053a07640a783c680bb00340e78a97062e0172032c3cb001901761e58b3c805b033437f400d805a003402e8b4309e20862016c00d043200b4586805d16862ba40a38afb1612303436180b51652019464b822f152e0bfc0354147816a2ca40168b0d00ba2d0c5748c9703962a5a05ac02d161a003402e8b4315d20c7c05a8afb03822c041e48b4f0c8239fc57b40b5801a0c7c0168b0d00ba2d0c57480b5152e0f245a7814715ee19040e28b00828f0bbc066852b15162cd205ac065005a2c3402e8b43028e2c0405a8382828f003418f8c0080cb00b4586800d00ba2d0c57485130a2a2ca4580831f0382174403281c515f62bdc1ef8a9717e62c24022814701a208841bc402d80ba2d0c029802103922bec02e8b43044e13d45748241169e28ec016424187920032113c1c915f602d40e78a96816b0bcc02e8b43036e00340238307062a2ca459a80b5000a357c113863b177a06ec063871a844f0034574802d04330f245a7417581962b3a05acc0f168e01745a1800d14ca29a42ba852b0ade0ba426883f7044d00360068b0d0c8a01745a1800d161a014c59e80b5152e0c5c57484f502ea18645804175801a05560e18b0c80a71454010c1c3160100360068b2900ba2d0c59e80b5152e0c5c574802115f60e0c1208b0104422fca010c05d16862cf405a8a97001a2ca418b8ae903822c0428a83850c2e1b1411784f9169e2d1c1b88b350af22d445a585cb18a500365748b3d016a2a5c0aa805d16860c5c01082dd0a2615ec58681691d161a1c30986bf15f62ef462284ed09e213bc1728b4f168e0f7c1f2817503822c046168053044215940068b4b0a76314c2b885570b9608622bdc05d16862ba459e80b5152e15ec322c1c915f515ee0aa8d6e8a43031459a838915b902d659e81cb15f602d402e8b4315d207140e78b0119022c32262cc01160102d602e8b43062201ae0668b3480d303342bd8b3480bb0c94574805d00d6131459a8add0042010c0e881c7161a2c0456a8069016a2bdc19483891651131601c81d1159e2c3401381d3152e2b540e681c715f6082c038406b80d60c960e98a9680d72cf402e8add15d2019c021802102aa07440e681c7161a2bec1058071166a0c4c03583890c2a2ca46068321036613dc55280ce80e32c0456e804300722b3c03486150c2630345de81b3036213145a381bb00e21c6a02ec32500ba2c04073851e864b0c9428fc1cd15f50c9657483250a0f071c5804325818a2a5c2838b2906421b441ee832507be2d2c59a851903a22c3428f864506262a8457b4507870e031c59a4387818a2a5c18080c105920e1c56786151696303429081b1168d039e0628a970046016c02f8af71652141c59e83cb07922ba45a7814701a2039a28fc0c5152e008c0238ad500de184c62283df0a3e30445944ad582b2054c59e83cb15d12a961bb8b4695430fec59e45758aea2d2a54cc57b168d2a2e2bc8b4a94ef0324567451780222ba21decd1d0ede0f3435c436b82de12641db836b196d0dbe1478e4886cb065c0ca84430a2d089e16d836f06ca0ef422c413f800e001409f411781a2089c0a4811694db0a1c71485c88e330a646f687191cc529866ac8be90bc5297613d8c3487c70f8c3364a598b161b8c6e4414b84f619cc33a8ba70c4e2e540a5817a809f013c6b540dd893a0372384c41b0e11029613b80a48e5b0c1439647278476399226ec41709b9180624d8600856f1c9c15b408788d2021a52bc28d1671295623b8e5c896f0db425b4059864e0162527c27f1c1d17160ef85c4949b37646d1425d8b7a370212ac25504b91a6e14b8d32845316ec11444b5851612d20f0c24f03c119a624e8668872b10542544251852e10b421783950cb61a6c1288d709487358425245918b221aca1e2c5ef078928fe1d7842518ad28d66d986748ecf1e1439180f50ecd1ff62b58b4c8ce30bcc183867116551c8e13c827b0e451fde1d884290dc11fce23684e509ae17bc24a8beb09aa155a395c4e509be1caa2b9c5731a211fae11c81f31c2d1f962408c288fc317e45a647d583b61d4238ec72515b61c723e3c1db0ea21f062308b9a8f670e9471047af84f611940bd4231846e08c23d4ce290cfd09a60ec856504d219fa3cac7370fe61dfc2338e63052e1e523d3c485185d1d660b887588f3304241f8476784ee09e43b347878906177a3c1c5bb03b2158c6de476f8bde143a3b1c45f1ba51d662df82ad17ad1d2e1d8855c8aef177c2bb84a6827706a40078017035a04ec6f5813e8e7711ac66d472b8ade30da353c16d091e0d0c35346038c06115a394c2811c0d1c9e0b785bd051e2f5a120c20b1612055c12047198ce610b46124711873e3372384c595190d1c0e3968aa08d9328d40c746338016001431946ab892e1352342c2970a611a0e16f83968ccb04342088d388cc715342d746619752076a319c497089602f40cb461b88221292300c3bb025a10122f3c5a90b4a0e322f1c4110bb516be13e8cef056916ae13d8a5d003116665d38b948b232e9c0ed43c5892a11b42f483c50bd5156e66981da8aa70ec42604035892a15c2008c08b006a004229ccbb10a2f098c0c342b788da)) (q (ReplayFast.packedGroup 6 0x1ae004849e80d3002409840658012112a029c0090891013e004825c808f002421a40438012108201cc009083900de00483ec805f00241f3402d80120e3200dc0090035008e15286c6802f198460b400f8a8e010a004c7bd00721c540078009005e1e143aa8299056a19cc5d38e53091e076c617818f021206a40d6878d0f220aac11a400f89ca137c2b7802f0072002400b8037001e1c1c3808015874a159405c82511c4d003e0048755005e002400b8037090a003c0b7828f004600546178ba9172100563b586370f19003e0078015017e00b439182b50e3a11840a58c5c806f1d443c986370ef1005e27284df0ade174c3f94009807200bc27284df0eb200dc00b80090ade174a00bc759051a0a3c13a8481074a005c39b84611852383414b878a802f1c1c37e829708c230a2004c02f0eb200dc14680390012005c147810704ea139426f84d709d21ccc389877d0f4608fc27580e5049a19ec3548759051e139426f81a70ade014c61b85650b9a2bb40ef8aea806f00bc27284df0ade30dc26b85550bf612740b885bf09ca00543ca803718ed00e6017804f008e00e4023802f009e01943a887ed053209f415a8673174e1f543c94065808e00b403287370ece0ad433a867b17561aa403484851b0e01ac6bd87d680d70e9470140698eb62bc43a0406588c209ec02ec2b500b319ec3548b9a80a7014c3924047805e013c27284df001e00540238d010ece15bc01680bf0e3a0ad4339867b174e1aa43e380538f821e4a027c495009e17bc654404f8f2a11bc69784250196315a023c4e509be13a46318b17024215bc6f24043874a117c5d640398bf61caa01bc0c70182316c37383cb078239cc1a6402f8ff21ef401782790efd00be5cf87bc805b0a5c14c8744804b0a1c681854d199d008e2df82ab17ad00862fd8b48803f117c2d7400d876e105c202400180462d0c0008b1b001a0c3c54b830900d500360008b1b00462d0c279800d152e00940178b3500422c3400f86150c2e1a0460686d50d8a0b347428353069e2d1c5678b510ab2170c2e58b4f0cce08bc57d84c90b1a080401b401f804600040068039005e0cfc19c8b3516362a5c0128b4319b22b7402f801f008e2c04299802c803f008c01c8001001a00bc19c833f152e00845868b1b16863a1c57b83fb004a2cd466c8add00de007c0a28153159e04ec28b40218002003458d8a97004a008464780230002016458d8c73168500be0008b1b00462d0c279802f1652144c5f2800d152e000458d802318d22d0a017c0011636003454b80250072008c5a18323167a00bc28a851100a62c045a58b0d197e05640e08b4715f6031c56e8043192a18543408c0d059a15246b1402f80462d0c0008b1b001a2a5c63480231686000458d84f317c900b60228bf907f62bda006c0231686017403581cb15f600b45a581c51602008c5a1851500022c6c0178039009e2d3c2048b3d06560032027c50516a2172c5ef402d80462d0c01c8579166a0c9c0168b28807301940008b1b009e2a5c012802316861b1430b8069159e01c459a8cd9007101c60ba806980022c6c0278a97004a1b1430b80691652324c56e82ed0a661954580406980022c6c0278a9700460b3c5a1406580022c6c0118b4309e62edc29b8b2900462d0c28a84c48043011c01040598046014c5a1404f80b2013c594405980b2131202ec069168d016602c81cb15f501660118b4300b21b0c0324059809e2ca40008b1b005e008c5a18681059a0d3c03886c1177a02d45a384d900b22cd41a98a7680b306dc02c82ed15ba013402e40b580462d0c0008b1b005e1a041a8806a80e3008c5a1806580022c6c27981b8809f0334290402380460c9201cc0c115b9008e027851f00022c6c01180390c2a1a0427e405d96022d2c38d85fc8073071c580804700022c6c7448023838e2c040008b1b004a0bcc17d830d16522cf4292832915ee2efc0a6822519362d3a000c0231686000419240238002019454b400d96520e240628adc8003003457d8001039a2d0a006c00d00022d0c1e58b3d00722ca41908c8d1602322c57b814f0046039c6054023801a00045a18039165232341e88b4f0046017459a807103a20834586405d801a00045a1803916523234580804707a22d3c01183cb167a0c4c0378615181a199c027c1d1161900e60008b430a0e00340008b4307962cf4182803d009e2cd401c832f159e2d1c27b81df0c79013e0008b4307120e1c56e4001800202d45804001828e0174179800105922bea000c1c900ba0bcc0068b0d07062bec0d3814701922b3c10d8b4f09e2013c57b801101962b741798b35071200045948159063e2cf20a3c51500ba0bcc00686170d8a08bc1e88b4e8193011c179801e816b0324594805d02aa2d2c0e18b0d028e2cf419680b482ab0324594819f167a051c0aa419f80ba0cb437f414782b235bc0e08afa8193017418e8b351516017418e80b5966a32fc54c405d816a2bec02e800d07a22d3c0328a970046199c60686c30c7e1b5c10683cb06f60c5c59e40b580ca2a5c006805d07962cf418b815910a603f401f4065838a00341e58b3d00ca0c5c1818311152e2ca459a833100b215d45a3406580ba00341e88b010a2a2d3c11786c30d8a303430b8065152e072c0648afb159e00a4333406586e62cf202ecb0d0c8a) (q (ReplayFast.packedGroup 6 0x40c307806d0f41057614d80e109060e7438781030f4208fc13b806d1bde19cc33b8ba71746188c257815d0b3604241c583a114721f0c3a684191c350c6668e8738831308242eb87390422062407b8d1d016a106c18c41899a021f8a081c3b708ea0cc42ca8df5020606241bb83da863317d459f42098612084439c83190fea1fec39c820900121d5a1a9cd010e2d08263cb83a504110d4624c83b7055a010c6c8819d1c360d3e205841907b90cc623d83b70b2a040c20c83d6865f028c02143198fbe1fec18483190eae318c099812d18ee014405d831a84670ab42d6823284330ea410c432d857a0afc240838e864738746814321877604b40778c6c8633121422f832284231ce418c8321016a34040c28d2f04ca098c05480a3032a084419687d908ba1fba196c0b508be118c3e84211812e02d415d82c1057e08443f787d10ea61dec2dc816d0916153434f868b06c1084623f821106461fd2092c11b024a0142108c2110eb906566c1832700ca0652195c32706c908462dc847f012e02a4051832900ca318c19587dd0ee61e3c10881d90ad616740118e1f0f590cae15d823b0eca1e243568cb5198508ee15d82bf04750ca615d82bf0e8608ec3a643238b720c8a18ccd7b0641047e0c38263064e065429c811f06320192193c0bd0176006a190c3210e2d053e19282a908ea06545d8812b089e01440a7831a864b02f469f432385820afc0b68c3e842311fc16082bd07de084430482591a490c8639c8321021a0c2423f87bf064a1d5c08781090fea1ec41918c6e864b0aec16082bf0b72117c13e8c3f064a29145298149079628f2191c28f1a3a011c02f8322864b0b0415f8a4304b2096c61f432385760af458883cb16410c86184847f057a0b041f886090d6e0cd218fc1b718ed0c7622f84a4863700dc2d14319889e053a0dbc0bd036d0c2605a87e88013318c5f08d1d001231da108c2c1057a0842177c3af0dc10826151820885db343c174c38b14710b261a4802c816b02d43df41c78b7e071a113cc7707ba19a210fc3af15c9071e1b58d2e836f02ec01b8b14801b124c00640b5816a1f4c23583af043e1fec24a84bb084a087c3fd80b50fa60ebc0e387c5057a105c0db875718c632741d18b1e843f071c10f87c4836f1f7c38b8227036d087e1d1821e856f08341f485dc843f123415e82bf043d097616d8086844f1f7c2098716844b100c29782ec8423069c64c41c58bae088416440b5816a071414c8210838b0e7c10c87f50ff60ef40e2421985760afc12e41c5816a062c1a781c5081a08640db84170fbd06de24581b71846394a10cc0b503160d3c0e284250e2d02d610c8757016a08940b9873f053608420b9c5ef186e35cc294856f0a7605ca112c21917c2025c3ab82b7055a0a4c0e382bb04221f343ce8789074e152413c8d0706ba1942108c2bd057e0e7c246821119c908663fa82bb057e1514231827d0b121ba4347839f06b105ce61b849702e211b435c85c1077e173a05ac0b504f62e7c3fd40b5873e09ec23282bb057e0ba405a826305260ab43ae846d0bde2fac11282b4816b0ba410c840d092a11940e382bb057a0afc11385ef016a05cc2f5828d05de1a24349835b013e1d0c3b8831b0632376433842ef84f6183c3168c890eda0d5c3b442e985760afc0de417384321d5c24a82ab0bde17ac2f48529057a34840cc81731655089e13d82268433086417782ab05d2125413d86b9044f1d7411382970f350ba615d82bf05d10bbe0e387ab0d721ed42a282ee84330aec15f821905d315141cf8a5084330a5413d8219092a0ab435c8227838e0af415f87c9074e2ec43cd80b30aca0ad46d8839284331ae43ae42098172089a0e2c1c50fa6082439e82190d721cfa104c7f50d72123c10442258cea150c1124209841216ec3fd420988ca09ec14c816d05820afc10441c5838e0ba40e285b904fa0a640b682c1057e123c104c69d04110bbe15d82bf074e2942174c2bb057e1d243a6871f074e06f20e3c1c70eae0b961d884970ab90b3e13e839f059d0b5623685f2859f159435d425d84fa118c2a2825c859b010c16a850c859316cc2ce800084bb33b42c4417585a205d42c58d4f1cda150c3488c3284a3038404b8ba084830e7c65e423b9a061534374868f06c108d62c585c90a86353a117c49708de12fa113c2bd057e123c6048190838f071c21186b90ff61efc67c86fb0c1e1dd43c042258d1a0d6210fc2111bf1086624882bd057e0e7c67c82118ac2331a106c16d05820afc2208639031d082633d82b4839f09f46ae41cb88c615142d741c78846154c21185f3092a0ec474740838106058a0e2c46708c61cba0e0c545146d06f62a28a50837716e416082bf0882183c6f341b9855602d20dbc2c1057a04341f841b3893633820d6c29b0b76076413c8602835307e410f41a7857e0b04336419f84ee0394573817882eb11c43278bc501c21bac6ea8c5e82ab055411d823d1351055641d82391099054e23685d4829f014463d8094829b03a40284147892e01a40cc413b84f20ac2098c1211a8e058405d80bd0071036e0b780db08b1041e14b8c28802319ec354867317460a6c241845f0aee007a004c0090021039e00486328193002426340bf8012179a05ac00907890146004805080e700240394071801212d2037c0090959) (ReplayFast.packedGroup 6 0x6721f3c45d07cd0b4e1d5872080ff01fc1698338884710544c244218902337220ec571189634c2204c5bf0e610fe624c8dc687ef134c5ee43d58a5e161a019cc1d07a21752018c03300620f521f7c45f08c22332030c06108050fb66458400827b04f45418a8902ae2a3a1f4c45f08ba216a140c283050222ba1c9c0b907250f9e1d4872087cb16445cd43dd88e61c221edc59706f50f661db840100c631821e6c29b052a23ca1e5c295052e25ca1e4c213119d06ee3158c16809f06ec02743c798263a5c6f843c5890638aa112c123093608944d5438d87f20e321e0c4150ad90efe23083b984f6041a1d3c1eb15f90e4e2428e24871b36441ee8374812314fc048834c82ab0e340aa89cc871b0554421823f13410e2e4b9899b0f9e20ca1c4c973047a20ca1c3c399094d0e1614d806c870715ac4c0437d85360a944b5437b85ae39aa1bcc44701290d5e13b835685cf0b9c19b43778fb60ea422840ab84f602aa1b9c27b04ee225a1b8c62717c5000e310800281e30ee4078436b879a2cfa1b2c5650dc90d86230845d11710d762b2871086b715242bf435989c2312a0bec28102f90d4e2128e8e850f0a6c143434f85a60dfa194c32906590cee22f84a70d46340a198c23f136d0cbe06f801a811b330c4624003811a000a196c08d09990ca60468604861302342ff42f18c56330a174c90903b62642160cbab0b72384c1608c46859b09f414b82af0cea16e4731854703b21424160c433149d0afe2408106850f0a5c4c9400f850e003a15ec28317ed0aee11e8d98846b08d42e341478cfe184409d408b8552051c0458bc8856f328c65642758ad60e74662425f891e159405c81db17721c4211dc29b173a3302116c29b04f22e74661420b88be082a10cc39d0ad63912109c3a50ac23912106c3a51ced02863138bab0141082e68186a31b09073e14c8e3b03b50286046828908ce376c0be8589014103c60788bfa802300446f341a79a36361a080c47100e60b6462f408d8416073c046830908c2069c6c8855f0201069e184821904761c5c24081a70f7e103410581cf011a11840b582c1057e166c2d687b1052a083411e8213036619cc084865f0d3e097c116423b8476069a106c20b034e073c1ff8c62834f086410581cf011a0c2423082bb057a1f7c20787c5041a1f4c1688101034e157c5378d9100bf14bc02f420d8612082c0e7808d057a0afc10642198f7e0c24240821884b702fc1a8423b839e2c5c1054219811a09ec184846102d60b0415f8c3f04b630d2109c08d042309ec6e6420d873a31dc0598c02839f073c3ab41a7811a0c24230816b0902069c5f141cf8f7e0834184808d08c2073c73c420b84161fea106c08d04f61efa105c309011a118416082bf1aa62f8a0e7c3a50611017e5fc82f100be0dd20e3c2ab0b4e17b20ddc53d17d506766c883b7093a0dd41a78404816b15941518d12811b02d404687e882bb126c021819c823f28d4036408d811a1ce2080c3a5023d02be0288be0814f0b441d68e6d06f9023605387f502ba029c057808d1a021c5c20a87c5051e16ec20682bb057a34745f084c30202025c3ab81bb16220b9c02841bb85820f44168836f0fa6150c22e839d0d4d02be3fa87df08220d4a046c08d1a021fd2046c47502de103436f8717082a10443fa87fb0f8a1e943ef85bd1a3a2f841db8499020211643df8757011a09dc11f8485053200dc36482e702123382053c15d015e029c38b8475081a105420887fb0f8a1efc3ef81bb076e12643ab8c6318ee040413582cc8377117c2dc82c1057e05b424282990d3e08343398151039d060e2a38a6c823f2e6c34a832c814f1efc0ae80af0432029c6bd87b8814f061413a80f708be16e420682c1057e029c0b684850532083434f81090ce638dc0b240a79a5e025c0c2826308be029c6a18761038e0ca2053c48101ee117c206811f030a098c69787d30306029c16881bb0e9e1f9c24e8065033106ee20787c4823f16e415d82c1057e29141ec869f14b102be0ae82bb04221f7c057811f04161b7c07b87b903761e8414d8a45147a00fc3b182131481082e22f87df023e34bc04b823b0f0106560c28d2f04ca098c05480a30329047e2088716815f1f7c2078411056e082c08f80af0e2d082e3ef8411081e1b7c22f82bb053606ec52282d10e1a0aec522803f148203dc1688a3d0f3e082c1098aa2856f16e422f84830fbe0adc20782bb0e920b443a38a4503750ade16082bf02da32cc15b411f98d603dc38540af814e02bc2068065030a03dc3db8263089a2fea074cb15015a11e40c180e9023d0ade15382b68377120c22f81ba84230844241845f0b720b0415f81851a5e36d41318275012e162c6a185c70dc61a7c0b680ad0651084638b85d70b8602d436f82110eae35343d885f50f7e092c11e8b0e8423120c22f85b905820afc0b682a70d3e19b435986f30c620844253410189360edc078810104e209ac021801b05ce06ca138c49b076e11d40b78197176214e402182710c99084617485de84130764011415d84120c24108815c8633126c1938197065e14e2108c33b0f7d0576108815d0fbd062672f8cf882bb1fd40c4820906121ce418c87bf1a460a6c24185bb05760b0415f815d0662117425186b30d6a1a7c34683590a860dbc1e883cd14e10cc638784a90d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x322468188c2826b01c409a844909cb31dc05d849d055a3764060831a841724e400489fd0902082a224c44908f5137e2a4802088f7000c4fd436b88ba11fc208836a834f13846c840e3873a038a09ac1a7000604d2224c45d086b23f425a8980834f117423f8411094a1ad43138449135104d645489a50c520e742b6410f826a01b2038c4df086a069c22e800300e228b423f8411094a1af43078e5b074e08f408743a7926a0efc4bb410f88fe104425286b70c46290c13c827d126a25840878de880e3137c21a81a7000613a422e8a2d08fe104425286b30d6a1af45d38bab0c1e394c2728325074e11ec5f080a300e10e9e1d383bf182e2582274c003034e10d422e8a2d08fe104425286bd0c1e13a44b4823f049913a614b83bf00da24b2272c8df077e23aa26fc435119e10d40018a2d08ba11fc20884a50d6a189c21a8c8912bd135e25082f889a7034448f44c997461f6a21ac1a708ba084a1b5c43509490966287836b1a3906a62ca81a8834f000c0d382591a9627fc208845d0752128c35a868d128215243588cad1c3228221f5cdd70d650966001848308ba0ea44fd841104b1069e264847f07d622c40d38940899b12842b885650fc10fae264841108fe11741d4825989461acc35a8ba317da16ec1a185610bb233941c783eb04b219b2264c003145a000c24188a9034e24e2263ce3d139913166208cc31109130e43f87cb119912de153866488432e8c2108980896b0a8c33244ad8ac236fa24fc5fb18610aee4a78279120a2754242814b85320aea09cc27b08c2121414c814b094a290c09c8d3888a332444d1444d8d6a189c45d8c91136507962a481e484af09ec12b444b9bf624ba12bc6bd052a08f433e41e584f214c412b81e482a30e94253414b84f6112c0a58d5d0c4a05442cc444b972e09ec0a581571ab911266ac88ac88833244644892885130a245fb400f8aca003a211c29d04d10ade2a682b6880f02e401143fb83b20a8c1a185651a110f36681854d013e0ada0f2cc89013e07921e4c2a50b76388a1e2c45f14450ee623088ba876b12045f48d86874f267c68189208727240420a8810871b2b5c1d38b3a871715142a488dc86f32214644891486b7108c419406180c210020a4c56111d504e60a4813886770e7c1ad4033807a00ca13ac2a504e9086622e8218814f11c4053419f847e067a0a5c46102950cb61fd838c841b120410641c587be0712195c2990799063611c818c864716e42e242dd85321b2215fc23d13a9094e14b829911cd04d614b829b053223aa08bc45f04fa290a001c3a50005040e14b829b131d034e230827b1485026e1ce83a113c9000e12982dd0006034c04d898b090a266c19d891c81a31514709409b91c623ac47484830676234a013c23f04ee37ba001c2dd000611744c54003804e04d415f8299090a0b7425386bd0c1e01b44b381030005009e16e883280070b74001801988c21174445400387be0b7409a82bf0532094c4ce8003090a129c35986b50d7a2e9c313860f031e0c8c4484003853212144168705100211741e284a71c4e1acc35a86bd174e189c307818f172e2d8400c80d10096045c013809b00050c8e13d8b9702923572129c25313160b7609a8015057d094e1918135057e121422e84a706561acc5d38d79093225cc6e385ad0abe0a64242845d094e1acc5d3818f02122fb40b68343071e0b74203840b081a0ecc34f825318b90cae4198323826a0afc22e80b91c4d0afe069890501a60afc473401f852e007a15fc45d026a034c14b88db04f21f9209ac98113e6034c22e8481094e1acc5d381db11f9038e151839281b70a5c1df838a81a7034c4c580d301b60cac2408a2308be09f408340d381b60cac19180d2803f153400f40d386f20f7c1dc80d308ba12046c286bd0c1e038c4498895057e09f414d83c500da0acc15481350b361d7c44140e388ba12046c286b51756189c359834307be05ac5cb8c9101c6266c2dc8e131b921a7c2a58583076a1b4c2c740d388ba20043828837106a05ac24083430b7639141e28d850ace15a435986b50d3e189c5d58585172e384c069854b06590e2e159823d12650de622e84811b0a1acc5f683790d7a183c220838a857f224c3e7888481b7036c15f43bf852e37b215fc32b077e262c45d827b08c20afa1dfc3bf065611742408d850d6a189c3598ba3094217e41dc83c9089232443578966889337e444a43c99bf220da1dcc45d09020ee41e443bf88921204004832b13160efc45d444988ba12046c286b50c4e0024224889119122472224c32b00121106240845d1b0a1af430786b317da0de422083b917222292220c833077220221adc56506b50cb6335832c886b1ad43138da48843330c50343798936371c6ad855f08410cae4f98981065611743908a06865711742408d850aca1acc5f68c750e210c8e24d8271017a02ec023831b04c602a4021819884d709e462440c389360edc138826b017a030c18d40db894200241bc80da864309f4191427188ea126c13880a90a7109be24d832104de02a405183270086065a137c49b064203fc1958043064e09ba210c0b3084103fe14580ff0301036e24d85bd1a0a11ec5f08d57096e036c18c43798bea11ec1478d5709860c62137cbb104de0de429c428191020a044924433883231820cec1350b5a) (ReplayFast.packedGroup 6 0xbe40ef802d051e13dc27982971bda19cc5d18dc501321ca4216823b013a28a2016c431093a0fec14781df143e0aa46e28067051a07e40e38df514aa153c029802d1b22029c29682310499029e33a8be70b7a05c414681f9055237d42ca85430486075a033c8c71b9e06744dd8309055e19dc31186730ca6067c04b8a2701ca13c409a815b081a104c0338a11075a30cc16880a706920cfc01744f182120dd40598506896303940f98178886313c44854309847e26ea10ac3a30d05077e1478dc5096210c206ac5b11bd902765188dd11329026646581df091222fa022cdc5042a2f040908d4708fa13cc2b880b303be0a5c0ec823b02d61fc42b28a5f15ea132c06080c501aa2b3454a8099013a0114184421590ce0854407848910bd12c627888650962366c4858c77016637b433986530a11143e1b2888e8a1b153c0d541c7822a071a284cd9b0a0f0d944ca450586fe0e0416c834b003510c65cf8a3086f70204696421793be08ec4b84215906208ec43341df919608ec44741dd8b260dea0bcc65d0c4e05ec0bc8215042e10c40ef81dd149d13f608484f9891e063a029c54f0aa2014a27bc279173e26fa279c279173e2662147c28f185613b2278c637132913b61fd8a1e88ab07641df84551bed101e23287288677368419d43fb92ae0fec2a48d2714610fee203890b00120fec46344e99bc637d2270cdf91331134e2f084c38d2e0c6a112c2251a8912de32e867504d503ae05d808101d6058225ac081048e04c20a7c14f03b512c66d7890a88af09f411c82c108ad12b60928160894b0a6c5dd44759782351c23e80b31a8102ae23280aa84ab095430f444d8bf61102224c075003500864a685590041110624e82ad1bfd02e605c835c86130c246b340eb81d603e400d440784be26521fdc16f12ad069620d8c648347068c0d2861e87eb167442143c58a9a340c6b686e884830d0c2b08240816302c406743b5892207642b5840687370e7c66b436b8bd617a408a8529189616d41fa85c08637121c1a1839b1bbd0b8e1cf848f07f5061e414859d105d03be1458ceb01de01440c341b988c60c6a0d6c23903e606b20b7c4650a92027c6448ca517b5012643282e3109a2164411804906d620ca024c46d0b7a05bc14783b5092a06e42f7876f1a0a14142ab853b0a7a012422c84e107ea1ae21dac54917c2025c34d83b4877338fc5258702876b20ac6938836867f0cfc292833686d707a440442e390d22164171884c86370a5c33142e384fa1624376860f182e20ca15fc29903950aee731881c84b32e8c6fd421388c603420d3c01100b2069c171801f00120aec4f9405980b20b8c00885bf003e000c0d38a1904260ab424e8c6318ee3764009813f096213b40d54213878a0ee20d3c2e3003e000c50c81a704260afc4f94213882211fc12c41a7803e0b8c4ea405980b200440d38009042509664f9829501a622ea0d3c01f05c6000c0aa81a7136627cc0528904834f274c48189b113de042c242827705b9016617180110006016412c8c630026004463b849d055a0b8c2df800308ea293404881a706990b8e18d804705c503fe631832518ee04ac02880ff064d0ca635480da8637000c00f8a1908220cd4001801f0636286202cc01f000601641948003003e016406d86b30d6a2e9c5d583b515e2235c06d86b3174e007c1b54059943627bc48189b108be0a6402c806c8653117c7198e31014a26d2171c01f00060b8c10988bb1432178c35a862713e62e5c070822104861122109c01f000622ec230821285c7007c45d8caf0006007c50c80db14461ad45d5867f129d0b8617082e306510ee606d831b8d662e9c18d43b5920e394c4fa436b9ca612d44bd431b93e6394c4824259995e000c00f8213876a2862008c01108990436230821280230c6c2088011021a12842fc8258821b0434008801f000612842fc86af0772036c2528be90881043600f800313de0d8410940118006007c008845f143632bc08686df136a1c9c02389d68023007c0018a19003e036c3598ba30fb6263400884b6821b007c001836b08be38cc50d810d09590dae00f836b063512de00f89f2894b286406d86bd0c1e0e144d944518c1e0e12226c01f144911260d489d48883114445343b5889a036a1b5c4b712090c6e001801f1431053e5d4826a826b08fc6654047864a053c05d8047063600dc13280a900a201a467340db88fe186a038c0c117c1007e03880db003e002409a845d00060dac23f8411094a1acc35e8ba70c1e394c46d8379877e239a1b5c45d12a22424144c279073a39e200fc13508ba000c144801f08fe104425286b50d7a2eac3078d03077e266a00fca2b003e2642144c13508ba000c72c895108fe129435a8bab09a6117423f84a50d7a183c60b895c81b7036c09a80031182117423f8411094a1af4307887f077e224206dc1350512000c1b585e30d6a189c35e860f01b61ebc070827b1b9a11746488c8906f2244c1468595048633da06dc7af01c209ec22e82970566036c220823703510dae1da8950851304d4001836b0822130c09a800306d61174208847f094a1ad43138c89051225721b5c4811b0e1ad43138bab09d222045fb895284170a5c036413580e2000c09a844904161b7c1b5420b9272082c45483b5876a3222276c08f034d13ae5fb895c89d3)) (q (ReplayFast.packedGroup 6 0x642fd805d893a0ab42df8171186e35cc02e8358833b196c21e84ca82eb0e8420784a282c320640aec2a501bd01661a18d5307c20e3a007c059001e259a0abc2d905ae096a02cc00f099a077c02c80091135016602c84cd020b12842264059801e01640d3883a80b3003c02c81050012077c44d4105820a0164007815708be09f40d94157863e2272082c00f020a20ec14b848103c626da082c00f1076016414b800f033a27041e38155135e120420a80d280b3003c02c80111075037e24185630a921bba02cc059001e037c691889a81bf0a5c06f8105107a26e44e2847f08220cca082c483045a330c37c86fb0d52183c40a8105008e24946e68922820b227444b84110639037e0d5889a80b3003c13d82971076055c4e140198b7e126c0b880591bea0d9c2a0400f801e041406f801f00de03ac00c8991131622444b9847f052a0e74727401f9066007c4c540df84de037c0014105801e2d6c082889101d611844b98481052a03fe1d28e4e81f326744c881c512e5037e06f8b170246075c03d80f9081a267444880ff02c104165ad800f1122003c08288331322178c35a86bd0c4e183c5cb821101c225cc121815d0352266a0aec20d123904160078105040a1184419897304ae2e6a082cd4d04f6396c0ba810502b905d60ba8b9701c237c41ad417588c20dc2082c6bd0c1e04120aec4611d4504161c482b280b30a3424e82ad0b7e05c42ca8df514aa150402c8c1303f6153c1a58105065a02fc0ae405988ee0162075cd47048a048419280ea81ff08dc163400f801e07e2068cd8109020a5c43f8735118222940ec8565074a0d9432d86590cae194c21e843f068a0d1c34c86cb04c20e5c255857f03ea07dc27782e0801f003c0048d81036e21fc1df8565074a19e436784e880b316546fa83b706d22fc2007c4a1089a12842fd8c371ae60164001800f01fe0d6202ccb5b00b20a5c22f888102ea12041cc8c2880bb15041a4841c80b3220414b805d1199003e02c80d1001e202a068c3e9052e09ec15a86751756080c06882ba8407216c3428824801f003c3ff41fd875a02f41938073069d05d60ba81fd09022d6c14b8881119a2024460845f165d07f60ba829704de2204466845f090230d420681fa82eb080c24081fd08c2103472c8861077e05d433d8a2b065221a2102c2430465080e0fd840d090207f614b819e83f712742df81710a820d2c1a483b707b602fc1a883d90c02041408041f989ae07e2046c4c5011907e625081e78bee15c42b28b4c815709ec23080ab0b5e0d5461441e38822067a0efc27b036d0176230805c82bb0574021840b07760c9a054c08d0f7622e2037cbcb1a1602a4051806e83af037c07c80df024601ec0b141b788c206ca0abc56b08c2120c6748def0f0e055c6f041b389020e9408341a1894221842158b3e833f118452e417f84fe0a8c0c8409988ce16e413f809f0132340c37186eb0c3e18340bf418b8546338a0afcd2f01ee12b204cc54d013e079c681408580f6057c19740218cfe1b8c32980b4802f16842678bde800f28040038013137a249c2a3801704fa25940c58565004226fc2468cff01320e8c04289ac80430c7c010418b92ca0a5c00989bd113219fc371818b05ea26fa0c5c013137a31dc0598268802f001c0098016816f0a64022c4671cc5001e00380b7033e08fc010804501d220c40c58820808b011448d8dcb10f9011611f804503170a5c60b8dbb0ce901160c58e15106236bc022419f816e008412686731746067c0d082cd063e37e44ad41a1863e13820cfc957059a1ea444740b7816e00820c8c1d90a8e16e40cf82030646068205bc8e504ee0ad43398675174e02dc0d98191047e36ec6bd8830832309dc47282b50ce62e9c0c881b39236076c46c4191859a265205bc27711ca0ad433a886f016e083c43e8a21111d02de472824d0cea19cc5d3886f0b7209dc5358191016e23620c8c147059a223a05bc48f10fa063c0c8804b816e012c05041ab836e09c20cfc5b90c96081462c81e283330dfc60d82d70591001e0098a2e800b001c002814282f3031c63b40c5818a31da0adcab515660c0c555407d807a0b6a010c013004101de03e80770035005e4de8965134e005c476413584ee2e7a099c5b30b0e106c29781b281db046c03340df9a8a07ec193406f80ca11142218199032e09b405e832700de037a072cda703b503560fe80ed19cd029e0398504813b0f24379409983b2008c0598cd714e608aa033c081178d01561428d1480a70a142a4809f06ba2fbc683402d875a109c6a740139402255c01681df051e371400982f91b360354339867500a605ac27b823f01ca1ca40bc842d03e6085a029c8cb111e1e0c451401389da10c4156849d005a05c40ef828f0b7a014c009805506ea04cc096807300cd015614681710b7a02ec05e8df50a82367c1b3836d00aa12ca033cdf50a820d2c1b3805502b9004e6e2801318c5015623b8595020a0b6461e40139b3605146d5828d055e19e436782ad02e216f409f8013132a15946fa85430a9e15fc2be81ab07320e8c29a84b31422015403182d10671014e0168d9b03be05141478dc51b560abc33a805302d6277425889ba80a700b46cd828f1b8a077c0a28dab055e19cc329843118ea143a016c431005a13cc14b8ded0ce6194c1b280b31ab6) (ReplayFast.packedGroup 6 0x2cc6d78083032a254424088c11322013c02e401d832a007c6d7801d00ae007400f8daf12e5007600f8195010631dc05d8c6300ca007400780b31b5e00b40f9805d053a11fc068846101fd00b60ca8083003e31dc05d8c6300ca00b400e800f016636bc48e8981052a08e40688c85131500b600f8daf005a06544b98057914a077c4e6404f852e118423884551c9e150c1cc80a6805b0654041801f1b5e0ab424e8dd918ee02cc6318119001e02ec0328039005a07cc02e81950106007c6d782ad093a376463b80b318c6046400780bb00ca00e44c0802d88fe007414a823901a211841ab80d30cf6103435483870201007e0418195003e015c016804f00b2003c08189d313b624c4450899102d60a940464059809e00b402b801f0106065402c8d47064a048424080bb050e035401c801b00f604c40b18237081a045a02cc9d312622e64450404f805a015c00f847f00b2026404f804f1a8e0c9409080bb01aa00e400d807b02c61034213809b0d6224f204fc01f005a026450389d512f607e449b409980b211fc0168057003e026414d80ab01bd02664ce8a250372257a02cc02d013e0162027c3cd126500b602b801f01060654027800f013202a40168990815305ac4aa8a1d03fe264a04cc87b01522232046c1d90131015e00f808300ae023407480f9020707ec4ff40f993a6276c498815d12dd03a600f8195010602341b0805701d60dcc4ec8d47064a048424080bb050e035401c801b00f604c40b18237081a290a046c057003e11fc04680e901f211840818d47064a048405d80d50072006c03d8163081a109c04d84a30d662e8c661898082072754499815d12e503e6074808d00ae007c0ca80f910ee07e444340f9910a21d40ae889e81d3023402b801f0536027c06f85310432247206fc94f13160764115409f832a21fc44881f911490236503805908fe015c00f89e31a8e0c9409080bb01aa00e400d807b0262058c11b840d01a6176c14b81030d6a2dac4904057803e020c0ca804f011a027c4fd808301d626dc02b8950813f0a8443d88b901be2232046c04f010602344ff40839a8a02f405d8039010502360278221003e003c04683570cea19ec31386a9172e038404184811b0e2872041c1230836020c118408d832a05c446288d10936350c091841b076e351411885bd08e610cc1318459017604cc69a85d4809f007c074808d08c2310437b860b0de611fc04f894f009e247204fc00f08c205ac34683c913160e741a1809f0a920d7a046c195011a22b2074ca07011b0714046409d84f207f2046c295003e03ac02c8a25138608144af4059832a233a02bc16b054208e410181ad190a2622027c56b06ee0e7423f8058803f03a400784b5021a007c4c88a2d13b200b6460895102d6027200fc4b5021a013c00780e9005a16cc00f805719861bcc5d58af11265015e2e184a10b3a17c42b88056805b03a400784b5009e007c24089e30506117c2dc81f3053a233c4af816b03b2384433786b50dda17242e385430b1600b40ba8a14803f0a0c4ce808d12e60a0c620847f08be1bcc5d58bc50b92162c2a1802d0a8e007c48c408d88fe0f7c22f808d0de61be45d586a90b92171c2a1858b005a05d4444404f809e03e4515810d8936048c20d83b7080626ac11883d5182503e6027899b001e03a451988cd13c205ac15285bb03e631043798e1112b9013e26685bd08e203a40b884a10bf203e4086849b1a86048c20d83b7080626ac2a082630a5e013a07cc3df01f104364468993021a25f2118c3b7044908ae23a89d4842f076413b8239096e09ac3f586750b162f9c6e1836e811b0234262888c8407120c6a1829304da048c6a284610b56034c070840d1a2e080c0b1420f988218ac1ab420584723212101c07b064d07fe0ec829d013107f611c84a483f7351c6a680b313de09d44be409d813a330a0fcc1d908e9045608a81fe81a3034444841f7889625020fac32b0569044e08982dc81d7080407541f1834e21320f1c3ad1865075e230845d100d06de71f83b914961cb431741b386022dca0d4cbd9095d06061fa886a82af0edc0b8847108120d240ab406b80d606020b0c84902c221420d0c07b0891067e0d3885681c71174071406197e601820cec22d1221041631b893c81d703ac09c810481cb09ec15180e48273005400b4105802e03ac36f88ad01eb11841f240eb801e005c36f808f91fa077c4384017802e259a00fc40f08be0eac00f84a307d6245200fc45f15e20eac66a4017802e117c00788e713020a64731891c802f005c007808f11ce03ac4cd8991081e26146c98a571316007c4b940eb801e239c4cd801701ea12144c08299033e224200fc45d0752007a047c99b07ba005e00b8966803f044c14f4017801e007c5ad8981074a239c00b8e211001005e09c8890801f005c007898080df136c6fe4017802e003c4d44017801e07e4037801680bf017c63c8d9080df31dc15680b301d601bc2df817100320414146827303e2017649e8481115a27340ec8285074a15940b5829d0339006663b849d055a365404782b91b21005e0fc800f109a00640d38c770176318c24e82ad0b7e05c400b828d035237d42868c7e802f069c6318c77094217ec61b805d002e04ac0fe81a0835311dc1468dd902e204fc5268d9f0965006610280030942))) (q (q (ReplayFast.packedGroup 6 0x11c1d3401d803a009a017c00300e9009e0018832802f000c4c040098c9206fa001c003002e0054007802700ee330c00486fa804f00942b880030022005c2508d230bee1ff2001c015001e005c0138003003a120c4048461005e0542001c2a5003a200c2b58cc3000611846108ce90de60b4c1cc840d0c4e211c0428db8805f09dc1528c26804f009c00b801d198606ec0174027802e00740018d23109e08b44124017804a023400a800f002e01ec10586750c4e35644674017804a023400884a11a46079a00ac01511ce005c00a808e802f03ac00a88ef009e005c2418015004e000c66183a50df21aa42548411082a23e401b88f480ef35642648624804f15ac013404f803a0054408401780ee005604d8015002e121405580ad08c2013c6ac40ad815a005444840ad802a026c0558017090a000c01280ad017200dc05f8277021e08fc33d8def0d5200940bb8415066902fe0018485015a02e401b8979074a10540c440b9802e00944be8277047e0b0c6f740ad874a2922055c015003a20ca04dc01d002a009441b80170136035444a409b802a009400e8837002e000c4c180a5021e264c33d86a9006e0e941ca8986811b0074046401586c6005404d4037815a0eb401b409b804a159405583a501350236012886a80f700945034077804a244203ac99d004b0094075800f11de01d4012813880eb009407589a8805f083440c402580ee01ec05c823f011a00941d280d500ea093433d86a91aea12a4460840d005d009603d80b9047e09dc04680250902093433a867b0c4e1aa46ac88711182052c16e8499074a229408484a90b5a103463040b9811a01ec06a88ac804b2984012407b80f602360018d2300ed00be24e81710b7e0edc2a081dd06920d2c05f81571b22146c736852b005d00de0f1834b006d01de03b80b901a6023203bc0b900ee0a0c04684a101b6037c0718299052a127c47840e380ea02b411f828308be11e40a282b3023e19d433d854317561aa42e384810b16045c253840d07320e0422980e318260e4a071c49905ba042420285a90b4a066206fc45f00ea128447e849f139a1e9c0858e690c620a7c206841517560e6411a89e881b702e403b828301be08fc2408e4b08be01d40a280db063a129c484840d10c20e646ae8675175608d206fc45f086a27ea03bc0b9011a01dc48780d3863e01d203bc0b9140a09dc2508485014a052c06f8a2a806f37c420c82d101e201dc1738036811b023405c80e301a608fc0a282010942127c12585fb161d023605c80e301a6023406a88c0811b11fc2088a61011a2242069c075115a29844fd83c701a627a2071c0b9094228141f788cd14c21ca4515829501bf127c4f040b9803a02e4106882281ab11841b88d5881a70e841e040b9803a21a204fc0b91772062a04ec09f140d02660ed8972811b08fc14b8116810b09440be407b803a213400e8809003a077c419402590e20294456400988a222b2001c01d03e2000c00e80eb00ea002400b80e3107100260018075003a002400a882c801309dc001848500ea007422e80851065000e00e80df004a01d400e80d30006212423d882b08fe0f9c15e88510012213a001c01d00ea034c01282770006002403d8481011a041c04c4003803a01d40698003004b01d400e80d300ea009400e884c810b0ea40834025803a02140124099905a0af441a4025803a01d4240808d106609dc0834003803a03d403a84a1008e000c04c80d501d203e404e8e5b0bee15640ec854d06420f1453c8323004903e64138819041e205a074c85d1092083c41f40d580ea035441b409d813a21b206ac07501aa20b2001c01d01ea011c001807517c2347404b80e101d220bc40f8217108103a600e804701d6000c03a84a101d103d603a8161105503a62fc824b02aa06045ab40df80ea204204ec825108a027442740d5800601d441588351026061c0d48d028133000c03a882f1096207c4318099050e21040ec854d08ad034e075800f101903461be8983053a273a055c3e5130500ce23983d700660f4a04dc42f0135029e23880a68153121c10a409f87be131a04dc48f0ab50266001819e811b0e94024405d85320172042c07503ad01ee1f48048802305140084075828a069a032cc6302ed015e2b28148805b035c0a1401d803a24f400e8065005a128468089f30ab2137a00ec057003a0194046894f01d6050424284ea80af007402b404182522f1a00ec02d003a0104016801d023a049c0288d2e808303dc20d83b7030a168c0b2816304ca028c03a8084803b010400e845d0511007600e8041011a00b407b85a3012e01ec487404180ca286413c8065005a0074075847f120a26cc02089d500b203dc2d1805100ea091c0af408d9a0200b203dc2b71a0501966bd802c80bb0a9c151898280b3046c06a404f8c4a189c7288ba717460bb2016c04f005a016443b80f5122d0166027802d0c6e2602027c04f005b00b43d98059002a21ca02cc637112100b6016801d0f82236c00e86bd0c1e0de202bc01d11b5013e00e88fc808308e4089402d803a21c200fc5b71b21007600e801f1b5e020c0ca802d12de22840ef89c8805b007c00e8c770166020c0ca802d1432254424088c100a62642016c00f03e6007c156849d1bb231dc05d803918c6019403d811900e60b6402081af003a) (ReplayFast.packedGroup 6 0x2cc24b82ad1bb2159445b827b056a19cc33a865317561b944a482cf146e00cc4a1408393a208f403282ad004e125c0b8811f004e00c414b806518ee02cc509827d0aca312433986530dca251a032c9e901562854032808310a6274411e8a0f094a093c36e4083804e020c50a406580ca048c4298027012211b4032812d01ba27a450a80ab00620bc406140dd9aae0c62061c9d1042222da048c0270be61aac04840ab804e00c44f4829705522f240bb80b30156252c37286570cf20efa055c02705522f2405980ab0061019650a80270062125c4f4819700ca02cc055cdf90dee1bec32b860f1cf902a626082d50975029e6a28225088a031c37040918062024424680a713d627942a2839a814f282c01882cf142502464f68a0d059e285a042c0e7092e11bc0a680f3064e14e2041c08119a227a44e88df90df6183c1ab89af049210945e1404f81ce33442b88031009e281c2b280d1003e107c17589fb098e16cc658401f99a2273400f89f309a627ec6a280b30481013e212804f0062159404080e70ae2125c00f8a25059e28cc23684bb010628b417582df15620c5c5bb404f8062159414b80e719a215c4027801f012211141128084809f0e8c040841f0b660bac02783af16de0c1c55b409180620a5c0738cd10ae2125c00f84bb010602162d982eb009f021450c8d29009d020e0638d448067150c083403180660b9401883af0ae226744c283a3148d00c64c0803300622674041804905ca37e437b860b0dea18242468561132226141d1841305be02a41c780b308761e6461c4033812200cc4c04091810620ca019c03105ca00cc4c889850bde266c24b848708d2318c0848c770b7e05c4179841305be0e8c05383f307e2166c1d98d9108b202441d780ab003d029e13e849708d231dc05982ad1bb21a843528bab0c16084c1c8898b068210bc1d780dd014e1722019c49708d205e425f40318066318c63b80bb008605c424b8d4d055a047c2348ae5076e105c061803107320ec41d78409044e0d041a6840109a2148c4cd8891130a262c0de82cb036d00ce4c080830066087c0244033882e353472d801f024225dc4b68ae5076e030c24682410762229408d80b3080e25d40cd803312c5048600f8ae50242263c061889503ca2482090cae50242030c448412184220964339411f88da17bc1b586b881070b9408f80b901ce334424b835301060ebc2d9857105d626744c889730542021208fc2e51309046e6fc86f31756084c37d860f04fa08ec6a6896d0422020c02441178532369c6c640e38026038a08ac10b06ae063433984371c5d044e43c85471179043e1c588d70a8e241a053c543014d043613e8cf0820f0ebc053400380062392081c0031c09004e00180128093000c024410180061dda07fc003132d03f600188c881f3000c4e540f5800627e2078c00311f503ae00189f081d3000c4f340e38006256206fc00311b1036e001893a81b3000c45540d5800625fa069c003121902fe0018a0280b334bc07b8059084a028c09281a102c502b607e859507ad00ce2ca803281572bcc73f8b1e813f123c04f408f9ad2033a03ac003118d012e025818e803f11ac1774019800e005e011808f0046005c1488019092a02b400f816b04f2094c05588e700ea243a055c0ab016e266c0f48a22803f270405b88ee8033334463180190232007a056c89b119a22442a3829703b2115c16088a50cea3344135887102da05fa011c017004630545164023802e09e405f80e719a202b423687f701a6008c4e189e306ae26740ec8a1502d619cc655857105d6159416f8a74804705ac66880d50912083c66880e712e6158c66081d900461bcc0598be71872015408c89d500e60ebc68640d589120f2c13c8967134207642b18cc109c6129437b82231999034e13c88cf113607f445240ad815a02fe00b80bf02d609e412980d311de2444473848903b233042718d410de61bec0598be70c1e015409d890503c20ebc1bd40d3802e305431b899c817f233c438809b876a224203ac191028d007e63b82ad0b7e05c400f4017800601d404d8017145a28ac513849513220b3c1a983af1431005e00b80078006001a00bc075002e02e4056401f822a007a05cc49702f20d4a056c5f309f5005e03a895d013621fc4af849506a60e641d780ad002e239a056c46702d6122c212846901ca262c0e0854506861bac5288cf50c1a0b2c1d98cb91bb502ae1d78352813701d4494887f12ba0a6c7008df8811f109435c408d83b62672042c56119ca0b7c37b8b7d0c16167418d89d480eb24a4001801300ea0ebc690813512bd01de1688d970b960f4a03ac003002601d403b895f00f7000c00985ef088101de6688951041e24ca03ac0750006004c21286b912bd01d646d80030026109403a83b1129e12440b6829b0b76254443f84650ac233941cf8343165a36fc1f186f280eb0a6c4a7804f92a2251c2b084c319c900de2a488f6805f17942d680d8804f000c5084025879e075200ec00312ad005e1678904802b000c4ca40118a8e151449b400f945e000e001801d002a003c0178017070a19d43138d591122009400e8011094215c401b8027004a00740088003002a06ac4c94027804a15c400e80110942009c01bcd230bee2e3a013c01d004a000c00a800f130610e435e860f06ae)) (q (ReplayFast.packedGroup 6 0x124c2f985bf08d22f0c3a5803901f60edc22c829100c2024c01784dd0156301c0ea84cf0369009e0138abb154e035455f4027804e2d8c05f8b66804f039c0138b848043000c20f8167023a049c01080af00a50086001841f012203840b381090026008422d846d0022043c00a8d81053205ec3128ba709f10086001841f012203840b38109002634641d880c700e21ae42b88021006f00dc02ac05512f6003c49b40558a92027c48b4037806e2352010c0bb01220384084802100ae015447340219b0201ec010817b17aa07d203dcd81085a36dc0fa40718026004408780151b020a6415a86730cea2e9c3138e0b031d012e0218b6301862d72021c02701822dd2018c0f70121008645d854910fd007e1fb83fd07fe0222009c003003e00840628071044e31dc0598d21002600c4025895d0aca034c0528b1f01a22a32010c0210ae2007c021807185ca000a010c5650061007e01885650006125c0638bb105520ebc1d8801f187205e42b880cd0062008402aca9500aa2c9c6008e7f19160e3405f8b4080ab030c20b8b3a8043327409f8a95164e03440608b4118e22c62009c003092e004c456802107620ebc06680c702f2007c2b880831872066c5d882a900aa327409f800300ca16cc0388ac716fa01fc0608b6880ab000c24b8021018e2ec41548293075e0ec400f804902f2020c2b880cd0732004c456803100e2329c25c80550a8637d412580a880ab15fc36586cd1746194c5f381f703b20a1402a81ed13ee08a44e3402180060b940104071927e2814008801c804300842b880830087034c599402180060b940018d21140a004c456893f006200842b2801c8067134416b834c8043151c49e401d88ce034c5d6401389ca000c009822f0be6355c5f080710116028c61c80430139005643f8549022500460088a048027000c23784970196031c29c400f816e02d2003c49519f5000e007800700261b7c001807b1409000e00a80070dbe000c007801d01b200840784003801e004c08080db01c6037c43f8881000600cc15a40eb8bde125426a83bd02e603ac43888db02de2412075c4950bde1354074891d0bde125426a80e913160ef40b7889081d318dc12f894e80eb111c03a4027861a009a073c30f004d0356185802681a70e8c01340d1860e009a061c305004d030617d8026817f0c5c01340bd8536347a056c473015900f6026803c8177396c06840318062003a02fc05f1c9902e6281807c816f081c0c540ab98c20edc1f640a58b02305a050c3b1014e24aa048c169027a0122044c0270802148c0db40878ae2020c0328b8a80ff307404882da80d30cf4034802680d706dc0134033853201143398675174e00ca025c297077e34dc1b24033891e0a640258d8a804f009c03f8a14804f00cc01389e9010e284c4a3806b1416118c48082991cc5009e0358a0b1202009c2f78a13057e27a2043c947004e240424a8279004e32a43578853135e08fc7208ca7141d01ae4f4806b00662402035c027075e2b94013808700fe28541d78d2100d6284a043c027075e2d6c6bd89af10a62b940528a0e80ff00cc4808363130901d622784bc80d700cc035890100fe0a642e1807510fe398c0e5845b147e22ca03ac0b700e901fe45a80b7128901d6245829902da09f42dc8117056a19cc33a8ba70346189c0c78bd302220224050406b920209f414c8853056a19cc5d38e53141d01a605580c30172034c556405f88da004a029ce8d12ba152451140238046097201ec5190db1008e043803d175d003e0078c770045003e03a80d50aca036c059800f01ea014c2438209017d003e03a80d501b6001c007826f1a9a036421180f880a7318c05e80bb00ea001c02980d905160304035405380ea03d424380bd00be02cc06a80db00a603ac05d80b300ea03542b2800f01b6151c303867f04d20e641d186e9053a03a436780f90afa01a429a807e80eb003c00ec015052e01d4022801c80eb01d436f800681bb32fc296856f0a7e0e02069c0c305fe2ae2061c0ab01720c4417e8aae81730c5418981b28157056c5598317060a2db2054cb3b1616056454a40a7888a320a04ec5b300ca000203dc07b01a502462858152810b15842b2898e81070e0c2b2898280bb01740c9407b81fa039407f404f888e30ea023c5651301003e009800e8047040c2b887e0803f008c2b88023003e004c2fb81031699008e00f80130899007e2128033003e00c405c804f0aca039c05c804705d6125c054857119a2008c60285270121008e05c8047092e02a42b8807b170e074c06380cb0336327c0e88bc3004501ee07380b9008e0bac24b80a90ae2021404080e705d6031c06581d1039a2f240cd807b193e05a4136808300460f4410e4085810a2dea048cb7b170e021606683051581020e5af8305155101ee18682f715622a740f58a8080cb131c04e89fe808f107c053401f884a02e4018856519a20344019801f140d00ce4f48065004e00cc023807b1a420ebc02440478066009c018829700ca31dc0598497055a37646318047010611bc0778bd11d06312433986530122046404280510dcd02461b2881a8107009c032803118ee02cc5098297116e09a44a340478066009c018829700ca31dc0598cd110aa011c4028269103500ce041804700ca009c041817318c604ac018829718ee) (q (ReplayFast.packedGroup 6 0x14009800711b624cc48e81151252000c6c086611ab9000e00988db0532000c1de8b5b12ba072c4a74007800e0004005801300060044006818308c6002410f8904801b0004009890f001309e400580051aba123c0a78673174e30bc4b940078002001c0028013121225444ec810b001e2642000c00b000e004c000890912a2053c4c840018442000c00b8c310bde16b41fc855f0026094c005800111ce236c487804503720b34438890516b623ba000c00b049a19cc5d3800103b62472000c017000600044cd871902120032000c00b049a19cc32985d70026094c00381d903da07bc02680010b3e147400486da802f002c009801711b602f44884017802e24742b9895e802f09343398ba7017a0232005c005002a08fc11b8007028a004c001825300160cc40aa892911de259c0ec816d04f21dd43398ba30ca634444e18c310bde0aac2d683f91382157c2dc82548017005c00a8005047a001c009800b1212239c46d88f118620672005c017002a001411e8007001603a44c8891d12e630c460a899c802f005400982530006002c00b80e9123a262c60a81cb133a17bc4cd401791ce236c482833b077d002e00a8b5b1b02004c1298005047a08dc00382b50ce62e9c174800b11b623c460a80171221002e0098007002a094c5ad8d81056a19cc5d382e9000a08f411b80990016005e00183af08d60aac2d683f90c3a306409b812f00e6037200ac013002a23f2003c013000e23f4001801711b6094c4738ded0ce62e8c6e880eb1221005e009800711b623f40028003121e151c00b890508c60794438825311ce04341e2823f012e1bc447740178026001c487801311b623f4002801710e22d6c477823f059a239a00bc01311fa236c1298044800f001c00ac105130100460758002800f00147298ba70ce6001c14c80051ca62e9c339806d002221fc36f8928802300147298ba70ce61dd2003c27b1c7100160018005084a001a005cd81001621fc04d88ce801703945cf899c800f21344198823039e002a002c003000e0044002400b80262042003c003000a0ebc23584bb000e21340038003092a21ac7048808800f00140058003000e0ebc26080a7015a17ca008c3af0982001c69185f28017000c00283af0016013c05384c108d601dc62b400b80060ebc0038cfb08d634646bd8019001614d4730808103a200d40b381090022032401040118006001c04183af19f611f4009873b019e150c059801100ba377431a401191c2235410488fe80170204001846b075e34646bd8019000e01a464e816718ce3324123808300ca034c5c040058006012421280050016012404082471785002e0018049002a125465480030092109400180150bde01240028081003a006c00885590556125412382210122007c01180cb002e071c0058501017207340258a9f14fa2a6c5538ac50056326a011c3530005007e3a58002803b107c020401b8006001402480590031005602480050006109400a82470102000c03c80ed0082024400c846f015e01440798c9f0036099c62b80c7012a17cc03a4015848e02040018013003a01e40338041021200541d88d49010600fc01b80230a6a007c2be4023804a391a00fc4210d95005600e801500ce042404082470122010400980fb193a01ac60e80370015005600e8067021202041238091008201e400980b90da215c4041801511fa13fc02a8043158500565b28b5f01862aa2002c003009210940248005002a032c697401798ce33242f6401580920014001846f097612542608d010be500160018017000a124c3a540058006005c2498005046e0124009801508da1ae468c8cdf019a032c06381d10392070c2b8801f00462b645488aff007a191c30b84e71595008e5698ac116aa2b8c2738615181a0edc0d880231719007e00f802716a62b8455e8ad109ce18541db8c0d004606c45c44027951e2b5c57e803d0c8e185c2738ac8803f02fc0138a7f003e2a1a013c0bf1529008e2e58ca0803f02fc05d803d03d6021404180570c8636041588c0d0ce629ec54283b709ea00a46218d89190a225200ac003002e2b940018017000a08dc0248013019a156416281d104920a44140801f0022043c00a8299055e19cc33a8ba70c4e008c07084fd02c5008e6ed87af129e073c4c6401f94b6009c00583b7003e049c60384cf00de008a00fc49302c6101403e83f7194e0f0c01780930065005e00280170091002e0058a9301a22c9200bc2490032004c47e89f313020b8c49e400b957e2e140618b78800b000c02480130102007c00b83b108522e4c0b3802d01ae001419b814307a2002c02d80a10161005e00f80490102005c00e802d8026059c0488063005900762128002802f01240018425003e0124040801302ce024406b81430016005c04780f71cad005e00e80490102007c0188bc30006005c6548495006a0082018c049010200c200ec0030092020400f80390d72014c00180cb07322f0c6978281002e2814023801d0d76229a01cc049003e15c406580810be62f840108bc3003100862d9808300ca021c56380c316f9007e02480810006124c20f81670122049c010846d0d7234641d88039034a0fdc03e801e80732fcc6458c0703aa133c26c803b0436017c0da40218006329c02480810042156452d8003083e059c04880f7024e) (ReplayFast.packedGroup 0 0x5400b80010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19272 : (runProg 6 (evenMask 217) (s19272,get4 s19272 0) p19272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h84 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4907 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1307,Z1307⟩,Z2236,Z3320⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5100 u86 86),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u29 Z1506 29),Z6739,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3633⟩,⟨⟨(R u106 Z503 106),(R (R Z5274 u60 60) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1825,(R (R Z7421 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2550 113),Z4054⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1974,Z7813,Z1974,Z1974⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z4359 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4961 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z5809,Z1360,Z1360⟩,Z2277,Z3427⟩,⟨⟨(R Z270 u8 8),Z5132,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1566 29),Z6839,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2435,Z3718⟩,⟨⟨Z544,(R (R Z5430 u86 86) u87 87),Z544,Z544⟩,⟨Z1847,(R (R Z7454 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2602 113),Z4124⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5595 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u39 Z2035 39),(R Z3024 u60 60),Z4435⟩⟩,⟨⟨⟨Z87,Z4996,Z87,Z87⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6293 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2312 45),Z3498⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5180 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2486 u80 80),Z3793⟩,⟨⟨Z563,(R (R Z5463 u86 86) u96 96),Z563,Z563⟩,⟨Z1871,(R (R Z7475 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2720 113),(R Z4194 u86 86)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5650 u60 60) u124 124),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u106 Z2166 106),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4544 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5044 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1483 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2333 45),Z3574⟩,⟨⟨Z459,(R (R Z5224 u87 87) u96 96),Z459,Z459⟩,⟨(R u39 Z1782 39),Z7154,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2515 113),Z3868⟩,⟨⟨(R Z612 u80 80),(R Z5508 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1949,Z7748,Z1949,Z1949⟩,(R u56 (R u39 Z2795 39) 56),Z4251⟩,⟨⟨(R Z1116 u24 24),(R (R Z5705 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2191,Z3237,(R (R Z4684 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4918 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1316,(R Z5752 u96 96),Z1316,Z1316⟩,Z2240,Z3333⟩,⟨⟨(R u1 Z195 1),(R Z5105 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1510 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2394 45),Z3660⟩,⟨⟨Z512,(R (R Z5300 u60 60) u124 124),Z512,Z512⟩,⟨Z1830,(R (R Z7437 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2555 113),Z4076⟩,⟨⟨Z722,(R Z5553 u87 87),Z722,Z722⟩,⟨(R u39 Z1984 39),Z7823,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2934 113),(R Z4367 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4967 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1375,Z5856,Z1375,Z1375⟩,Z2286,Z3455⟩,⟨⟨(R u72 Z284 72),(R Z5142 u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1591 93),Z6844,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2460 u16 16) u64 64),Z3735⟩,⟨⟨Z548,(R (R (R Z5440 u60 60) u86 86) u124 124),Z548,Z548⟩,⟨Z1852,(R (R Z7459 u16 16) u80 80),Z1852,Z1852⟩,(R u113 Z2612 113),Z4144⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u56 Z2044 56),Z3042,(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5003 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1453 84),(R (R Z6312 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2316 109),Z3506⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5185,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6939 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2496 49),Z3823⟩,⟨⟨Z568,(R Z5471 u86 86),Z568,Z568⟩,⟨(R u109 Z1905 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2750 56),Z4215⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5657 u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R u106 Z2176 106),(R Z3182 u64 64),Z4583⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5054 u60 60) u124 124),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1487 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u106 Z2356 106) 109),Z3589⟩,⟨⟨Z486,(R Z5233 u87 87),Z486,Z486⟩,⟨(R Z1812 u103 103),(R (R Z7200 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2519 113),Z3877⟩,⟨⟨(R Z617 u80 80),(R Z5520 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1956,Z7764,Z1956,Z1956⟩,(R u39 Z2804 39),(R Z4319 u86 86)⟩,⟨⟨Z1160,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1160,Z1160⟩,Z2199,Z3260,(R (R Z4699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4934 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1325,(R (R Z5780 u60 60) u124 124),Z1325,Z1325⟩,Z2249,Z3341⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z6787 u16 16) u80 80),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u45 Z2398 45),Z3677⟩,⟨⟨Z530,(R (R Z5311 u60 60) u124 124),Z530,Z530⟩,⟨Z1835,(R (R Z7444 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2576 49),Z4100⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5574 u60 60) u87 87) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u39 Z1999 39),(R u106 Z2978 106),(R Z4398 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4974 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1408,(R (R Z5867 u60 60) u124 124),Z1408,Z1408⟩,(R u45 Z2300 45),Z3462⟩,⟨⟨(R Z298 u86 86),(R Z5147 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6852,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2469,Z3756⟩,⟨⟨Z555,(R Z5448 u86 86),Z555,Z555⟩,⟨Z1857,(R (R Z7463 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2616 113),Z4156⟩,⟨⟨(R Z906 u20 20),Z5619,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u72 Z2074 72),(R Z3047 u124 124),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5011 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1470 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2321 109),Z3533⟩,⟨⟨(R u1 Z408 1),Z5192,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u106 Z1749 106),Z7018,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2507 113),Z3830⟩,⟨⟨Z575,(R (R (R Z5496 u60 60) u86 86) u124 124),Z575,Z575⟩,⟨Z1936,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1936,Z1936⟩,Z2777,Z4234⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5669 u60 60) u124 124),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u106 Z2182 106),Z3207,Z4603⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5070 u60 60) u124 124),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1492 93),Z6541,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 (R u106 Z2360 106) 109),Z3613⟩,⟨⟨(R u106 Z492 106),(R (R Z5255 u60 60) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1817 u103 103),(R (R Z7298 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5527 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1962,(R Z7775 u64 64),Z1962,Z1962⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R Z4331 u86 86)⟩,⟨⟨Z1254,(R Z5720 u96 96),Z1254,Z1254⟩,Z2211,(R (R Z3311 u120 120) u124 124),Z4705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4955 u86 86) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1351,(R (R Z5804 u60 60) u124 124),Z1351,Z1351⟩,(R u106 Z2270 106),Z3359⟩,⟨⟨Z255,Z5122,Z255,Z255⟩,⟨(R u29 Z1556 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2420 109),Z3686⟩,⟨⟨Z539,(R (R Z5421 u86 86) u87 87),Z539,Z539⟩,⟨Z1839,(R (R Z7449 u16 16) u80 80),Z1839,Z1839⟩,(R u49 Z2588 49),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R Z773 u80 80),(R Z5580 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2030,(R Z2994 u124 124),(R (R (R Z4412 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4982,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1414,Z6154,Z1414,Z1414⟩,(R u45 Z2305 45),Z3467⟩,⟨⟨(R u39 Z320 39),Z5159,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6863,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2478,Z3762⟩,⟨⟨Z559,(R (R Z5458 u86 86) u96 96),Z559,Z559⟩,⟨Z1867,(R (R Z7468 u16 16) u80 80),Z1867,Z1867⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R Z957 u20 20),Z5642,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u109 (R u106 Z2116 106) 109),(R u45 (R u29 Z3115 29) 45),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5026 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1475 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2328 109),Z3542⟩,⟨⟨(R u65 Z440 65),(R Z5217 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u106 Z1756 106),(R (R Z7076 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2511 113),Z3856⟩,⟨⟨Z585,(R Z5501 u86 86),Z585,Z585⟩,⟨Z1945,Z7734,Z1945,Z1945⟩,(R (R Z2784 u86 86) u120 120),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u106 Z2186 106),(R Z3232 u64 64),Z4615⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5093 u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1502 29),(R Z6685 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2364 109),Z3617⟩,⟨⟨Z499,(R Z5262 u96 96),Z499,Z499⟩,⟨Z1821,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u49 Z2530 49),Z3885⟩,⟨⟨(R Z692 u16 16),(R (R Z5532 u87 87) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1969,Z7782,Z1969,Z1969⟩,(R u56 Z2846 56),(R Z4350 u86 86)⟩,⟨⟨(R u93 Z1281 93),(R Z5738 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2223,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z4726 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4910 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1309,(R Z5746 u96 96),Z1309,Z1309⟩,Z2237,Z3323⟩,⟨⟨(R u72 Z185 72),(R Z5102 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1507 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2385 45),Z3642⟩,⟨⟨(R u106 Z504 106),Z5279,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1826,(R (R Z7434 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2551 113),Z4056⟩,⟨⟨(R Z719 u80 80),(R (R Z5541 u87 87) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1975,(R Z7814 u64 64),Z1975,Z1975⟩,(R u49 Z2901 49),(R (R (R Z4360 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,(R (R Z5814 u60 60) u124 124),Z1362,Z1362⟩,(R u106 Z2279 106),Z3434⟩,⟨⟨(R u72 Z275 72),Z5133,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1567 29),Z6841,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2456 u64 64),Z3719⟩,⟨⟨Z545,(R Z5431 u86 86),Z545,Z545⟩,⟨Z1849,(R (R Z7455 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2603 113),(R Z4130 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u56 (R u39 Z2036 39) 56),Z3025,Z4450⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4999 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1441 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨(R u72 Z383 72),Z5181,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6874,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2487 u80 80),Z3794⟩,⟨⟨Z564,(R Z5464 u86 86),Z564,Z564⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7477 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2734,(R Z4195 u86 86)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5651 u60 60) u124 124),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R u106 Z2171 106),Z3158,Z4555⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5045,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1484 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2337 45),Z3575⟩,⟨⟨Z460,(R Z5226 u87 87),Z460,Z460⟩,⟨(R u39 Z1783 39),Z7159,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2516 113),Z3873⟩,⟨⟨(R Z613 u80 80),(R Z5509 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1950,Z7749,Z1950,Z1950⟩,(R u56 Z2796 56),Z4252⟩,⟨⟨(R Z1117 u24 24),(R (R Z5706 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2193,Z3243,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4919,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1321,(R (R Z5758 u60 60) u124 124),Z1321,Z1321⟩,Z2241,Z3335⟩,⟨⟨(R u65 Z221 65),(R Z5106 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1532 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2395 45),Z3671⟩,⟨⟨Z518,(R (R Z5304 u60 60) u124 124),Z518,Z518⟩,⟨Z1832,(R (R Z7440 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2556 113),(R Z4079 u96 96)⟩,⟨⟨Z724,(R (R (R Z5556 u60 60) u87 87) u124 124),Z724,Z724⟩,⟨(R u39 Z1987 39),Z7828,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2946,(R Z4370 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4968 u87 87) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1381,(R (R Z5860 u60 60) u124 124),Z1381,Z1381⟩,(R Z2293 u124 124),Z3456⟩,⟨⟨(R u72 Z286 72),(R Z5143 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1592 93),Z6848,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2461 u16 16) u64 64),Z3738⟩,⟨⟨Z550,(R Z5441 u86 86),Z550,Z550⟩,⟨Z1853,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1853,Z1853⟩,(R u113 Z2613 113),(R Z4148 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u56 Z2047 56),Z3043,Z4475⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5006 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2317 109),Z3527⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5186,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1712,(R (R Z6940 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2497 49),Z3826⟩,⟨⟨Z569,(R Z5472 u86 86),Z569,Z569⟩,⟨(R u109 Z1906 109),(R (R Z7484 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2751,Z4216⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5658 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u106 Z2177 106),Z3195,Z4584⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5055 u60 60) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1488 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2357 109),Z3591⟩,⟨⟨Z488,(R Z5234 u87 87),Z488,Z488⟩,⟨(R Z1813 u103 103),Z7211,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5521 u87 87) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1957,Z7769,Z1957,Z1957⟩,(R u39 Z2807 39),(R Z4322 u86 86)⟩,⟨⟨Z1167,(R Z5715 u96 96),Z1167,Z1167⟩,Z2203,Z3261,(R (R Z4700 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4952 u86 86) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R (R Z5786 u60 60) u124 124),Z1327,Z1327⟩,Z2251,Z3351⟩,⟨⟨(R u65 Z239 65),(R Z5113 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1553,(R (R Z6788 u16 16) u80 80),Z1553,Z1553⟩,(R u109 Z2409 109),Z3679⟩,⟨⟨Z531,(R (R Z5418 u86 86) u87 87),Z531,Z531⟩,⟨Z1836,(R (R Z7445 u16 16) u80 80),Z1836,Z1836⟩,(R u49 Z2578 49),Z4102⟩,⟨⟨Z750,(R Z5576 u87 87),Z750,Z750⟩,(R u39 Z2000 39),(R u106 Z2989 106),(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1409,(R (R Z5872 u60 60) u124 124),Z1409,Z1409⟩,(R u45 Z2301 45),Z3463⟩,⟨⟨Z300,Z5148,Z300,Z300⟩,⟨(R (R Z1629 u16 16) u64 64),Z6856,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2472,Z3758⟩,⟨⟨Z556,(R (R (R Z5451 u60 60) u86 86) u124 124),Z556,Z556⟩,⟨Z1861,(R (R Z7464 u16 16) u80 80),Z1861,Z1861⟩,(R u113 Z2617 113),Z4170⟩,⟨⟨(R Z907 u20 20),(R (R Z5622 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2083,(R Z3048 u124 124),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5018 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1472 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2322 109),Z3536⟩,⟨⟨(R u1 Z415 1),(R (R Z5208 u86 86) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1751,Z7023,Z1751,Z1751⟩,(R u113 Z2508 113),Z3842⟩,⟨⟨Z579,(R Z5497 u86 86),Z579,Z579⟩,⟨Z1937,Z7548,Z1937,Z1937⟩,(R Z2781 u120 120),Z4235⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5674,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u106 Z2183 106),Z3208,(R (R Z4611 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5088 u86 86) u87 87),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1499 93),Z6586,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u106 Z2361 106) 109),Z3614⟩,⟨⟨Z496,Z5257,Z496,Z496⟩,⟨Z1818,(R (R Z7299 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2525 49),Z3882⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1963,Z7776,Z1963,Z1963⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z4335 u86 86)⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2214,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4956 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,Z5805,Z1353,Z1353⟩,(R u106 Z2272 106),Z3372⟩,⟨⟨Z256,(R (R Z5124 u60 60) u124 124),Z256,Z256⟩,⟨(R u29 Z1557 29),Z6801,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2421 109),Z3688⟩,⟨⟨Z541,(R (R Z5426 u86 86) u87 87),Z541,Z541⟩,⟨Z1840,(R (R Z7451 u16 16) u80 80),Z1840,Z1840⟩,(R u49 Z2589 49),Z4116⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5584 u60 60) u87 87) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u39 Z2031 39),Z2999,(R Z4415 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4988 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1416,Z6156,Z1416,Z1416⟩,(R u45 Z2306 45),Z3488⟩,⟨⟨(R u72 Z328 72),(R (R Z5162 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2483 u80 80),Z3763⟩,⟨⟨Z560,(R (R Z5459 u86 86) u96 96),Z560,Z560⟩,⟨Z1868,(R (R Z7470 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2708 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R Z959 u20 20),(R (R Z5644 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2122 109),(R u45 (R u29 Z3121 29) 45),(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5027,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1476 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2329,Z3543⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1761,(R (R Z7078 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2512 113),Z3857⟩,⟨⟨(R Z586 u16 16),(R Z5502 u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1946,Z7735,Z1946,Z1946⟩,(R Z2785 u86 86),Z4246⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5697,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u106 Z2187 106),(R Z3233 u64 64),Z4616⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5096 u86 86),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u29 Z1503 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2365 109),Z3618⟩,⟨⟨(R u106 Z500 106),(R Z5263 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1822,(R (R Z7409 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2531 49),Z3886⟩,⟨⟨(R Z694 u16 16),(R (R Z5533 u87 87) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1971,Z7783,Z1971,Z1971⟩,(R u56 Z2852 56),(R Z4351 u86 86)⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2224,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z4727 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4911,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1311,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1311,Z1311⟩,Z2238,Z3325⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z5103 u87 87),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u29 Z1508 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2386 45),Z3644⟩,⟨⟨(R u106 Z505 106),(R (R Z5282 u60 60) u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1827,(R (R Z7435 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2553 113),(R Z4065 u87 87)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5548 u60 60) u87 87) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1976,Z7818,Z1976,Z1976⟩,(R u49 Z2907 49),(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4964 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R (R Z5815 u60 60) u124 124),Z1368,Z1368⟩,(R u106 Z2281 106),Z3451⟩,⟨⟨(R u72 Z277 72),(R (R Z5135 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1568 29),Z6842,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2458 u16 16) u64 64),Z3721⟩,⟨⟨Z546,(R (R Z5432 u86 86) u96 96),Z546,Z546⟩,⟨Z1850,(R (R Z7456 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2604 113),(R Z4134 u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u56 (R u39 Z2038 39) 56),Z3037,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5000,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1442,(R (R Z6309 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2314 109),Z3503⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5182,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6875,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2490 49),Z3799⟩,⟨⟨Z565,(R Z5467 u86 86),Z565,Z565⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u56 Z2748 56),(R Z4198 u87 87)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5652,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R u106 Z2174 106),(R Z3180 u64 64),(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5048 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1485 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2338 45),Z3581⟩,⟨⟨Z471,(R Z5230 u87 87),Z471,Z471⟩,⟨Z1789,(R (R Z7191 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2517 113),Z3874⟩,⟨⟨(R Z614 u80 80),(R Z5516 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1951,Z7750,Z1951,Z1951⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4315 u86 86) u87 87)⟩,⟨⟨(R Z1119 u24 24),(R Z5708 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2197,Z3244,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4924,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1322,Z5760,Z1322,Z1322⟩,Z2242,Z3337⟩,⟨⟨(R u65 Z227 65),(R Z5109 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1533 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3672⟩,⟨⟨Z519,Z5305,Z519,Z519⟩,⟨Z1833,(R (R Z7442 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2557 113),Z4083⟩,⟨⟨(R Z745 u16 16),(R Z5557 u87 87),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u39 Z1996 39),Z7833,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2968 u60 60),(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4970 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1383,(R (R Z5861 u60 60) u124 124),Z1383,Z1383⟩,(R u45 Z2297 45),Z3458⟩,⟨⟨(R u72 Z288 72),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1595 93),Z6849,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2466,Z3739⟩,⟨⟨Z551,(R Z5442 u86 86),Z551,Z551⟩,⟨Z1855,(R (R Z7461 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2614 113),Z4152⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5612,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u72 Z2069 72),Z3044,Z4479⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1468 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2318 109),Z3528⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5190 u60 60) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1735,(R (R Z6942 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2505 49),Z3827⟩,⟨⟨Z573,(R Z5476 u86 86),Z573,Z573⟩,⟨(R Z1920 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2754,Z4219⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,(R u106 Z2178 106),Z3199,Z4587⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5056,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1489 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2358 109),Z3594⟩,⟨⟨(R u106 Z489 106),Z5242,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1814 u103 103),Z7283,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2522,Z3879⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5523 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1960,Z7770,Z1960,Z1960⟩,(R (R Z2834 u103 103) u120 120),(R Z4323 u86 86)⟩,⟨⟨(R Z1170 u24 24),(R Z5716 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2209,Z3263,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4953 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1328,(R (R Z5787 u60 60) u124 124),Z1328,Z1328⟩,Z2260,Z3352⟩,⟨⟨Z244,(R Z5114 u87 87),Z244,Z244⟩,⟨(R u29 Z1554 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2411 109),Z3680⟩,⟨⟨Z533,(R (R Z5419 u86 86) u87 87),Z533,Z533⟩,⟨Z1837,(R (R Z7446 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2579 49),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5578 u60 60) u87 87) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u39 Z2001 39),(R u106 Z2991 106),(R (R (R Z4410 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4977 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1412,Z6134,Z1412,Z1412⟩,(R u45 Z2303 45),Z3464⟩,⟨⟨Z314,Z5151,Z314,Z314⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6857,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2473,Z3759⟩,⟨⟨Z557,(R Z5453 u86 86),Z557,Z557⟩,⟨Z1865,(R (R Z7466 u16 16) u80 80),Z1865,Z1865⟩,Z2628,(R (R Z4177 u60 60) u124 124)⟩,⟨⟨(R Z934 u86 86),Z5623,(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2107 u42 42),(R Z3049 u124 124),Z4507⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5019,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1473 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2324 109),Z3538⟩,⟨⟨(R u1 Z420 1),(R (R Z5211 u86 86) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u106 Z1753 106),(R (R Z7074 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2509 113),Z3843⟩,⟨⟨Z580,(R Z5498 u86 86),Z580,Z580⟩,⟨Z1940,Z7553,Z1940,Z1940⟩,(R (R Z2782 u86 86) u120 120),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5677 u60 60) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u106 Z2184 106),Z3209,(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5090 u86 86),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1500,Z6587,Z1500,Z1500⟩,(R u109 (R u106 Z2362 106) 109),Z3615⟩,⟨⟨Z497,(R Z5258 u96 96),Z497,Z497⟩,⟨Z1819,(R (R Z7303 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2526 49),Z3883⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5530 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1967,Z7777,Z1967,Z1967⟩,(R u56 Z2841 56),(R Z4336 u86 86)⟩,⟨⟨(R u29 Z1266 29),(R Z5723 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2218,(R (R Z3313 u96 96) u124 124),(R (R Z4723 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4957 u86 86),Z35,Z35⟩,⟨Z1355,Z5806,Z1355,Z1355⟩,Z2273,Z3417⟩,⟨⟨Z264,Z5125,Z264,Z264⟩,⟨(R u29 Z1564 29),Z6809,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2424 109),Z3697⟩,⟨⟨Z542,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z542,Z542⟩,⟨Z1845,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1845,Z1845⟩,(R u49 Z2590 49),Z4122⟩,⟨⟨Z776,(R (R (R Z5585 u60 60) u87 87) u124 124),Z776,Z776⟩,(R u39 Z2032 39),Z3018,(R Z4419 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1419,(R (R Z6173 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2309 45),Z3489⟩,⟨⟨(R u72 Z331 72),Z5163,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2484 u80 80),Z3764⟩,⟨⟨Z561,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z561,Z561⟩,⟨Z1869,(R (R Z7472 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2713 113),Z4183⟩,⟨⟨(R Z960 u20 20),Z5645,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u106 Z2164 106),(R u109 (R u93 Z3141 93) 109),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2331 45),Z3564⟩,⟨⟨(R u65 Z447 65),(R Z5220 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R (R Z7080 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5506 u60 60) u86 86) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1947,Z7736,Z1947,Z1947⟩,(R (R Z2786 u86 86) u120 120),Z4247⟩,⟨⟨Z1101,(R (R Z5699 u60 60) u124 124),Z1101,Z1101⟩,(R u106 Z2188 106),(R Z3234 u64 64),Z4619⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5097 u86 86),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1504 29),Z6726,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2382,Z3619⟩,⟨⟨(R u106 Z501 106),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1823,(R (R Z7416 u16 16) u80 80),Z1823,Z1823⟩,(R u49 Z2532 49),Z4050⟩,⟨⟨(R Z695 u16 16),(R (R Z5536 u87 87) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1972,Z7792,Z1972,Z1972⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4352 u86 86)⟩,⟨⟨(R u93 Z1292 93),(R Z5741 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2231,Z3317,(R (R Z4728 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4912,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1315,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1315,Z1315⟩,Z2239,Z3331⟩,⟨⟨(R u84 Z187 84),(R (R Z5104 u87 87) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1509 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3649⟩,⟨⟨Z506,Z5283,Z506,Z506⟩,⟨Z1828,(R (R Z7436 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2554 113),(R Z4066 u87 87)⟩,⟨⟨(R Z721 u80 80),(R Z5550 u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1983 39),Z7819,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2921 113),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4965 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,(R (R Z5854 u60 60) u124 124),Z1370,Z1370⟩,(R u106 Z2283 106),Z3452⟩,⟨⟨Z282,(R Z5139 u96 96),Z282,Z282⟩,⟨(R u29 Z1569 29),Z6843,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2459 u16 16) u64 64),Z3733⟩,⟨⟨Z547,(R Z5438 u86 86),Z547,Z547⟩,⟨Z1851,(R (R Z7457 u16 16) u80 80),Z1851,Z1851⟩,(R u113 Z2605 113),Z4140⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5603 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2042 56),Z3038,(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5002 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1447 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2315 109),Z3505⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5184 u60 60) u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2492 49),Z3800⟩,⟨⟨Z567,(R (R (R Z5470 u60 60) u86 86) u124 124),Z567,Z567⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7481 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u56 Z2749 56),(R Z4211 u96 96)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5654 u96 96),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,(R u106 Z2175 106),(R Z3181 u64 64),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5050,Z141,Z141⟩,⟨(R u93 Z1486 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2339 45),Z3582⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5232 u60 60) u87 87) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1800,(R (R Z7195 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2518 113),Z3875⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5518 u60 60) u87 87) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1953,Z7754,Z1953,Z1953⟩,(R u39 Z2801 39),(R Z4318 u86 86)⟩,⟨⟨Z1120,(R Z5712 u96 96),Z1120,Z1120⟩,Z2198,Z3258,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4932,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1323,(R (R Z5776 u60 60) u124 124),Z1323,Z1323⟩,Z2247,Z3339⟩,⟨⟨(R u65 Z232 65),(R Z5110 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1536 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3675⟩,⟨⟨Z522,(R (R Z5310 u60 60) u124 124),Z522,Z522⟩,⟨Z1834,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R u113 Z2558 113),Z4087⟩,⟨⟨(R Z747 u16 16),(R Z5558 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u39 Z1998 39),(R Z7851 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R Z2970 u42 42) u60 60),(R Z4387 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4973 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1406,(R (R Z5866 u60 60) u124 124),Z1406,Z1406⟩,(R u45 Z2299 45),Z3460⟩,⟨⟨Z291,(R Z5146 u96 96),Z291,Z291⟩,⟨(R (R Z1627 u16 16) u24 24),Z6850,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2467,Z3741⟩,⟨⟨Z554,(R (R Z5443 u86 86) u96 96),Z554,Z554⟩,⟨Z1856,(R (R Z7462 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2615 113),Z4155⟩,⟨⟨Z883,(R (R Z5614 u60 60) u124 124),Z883,Z883⟩,(R u72 Z2071 72),(R Z3046 u124 124),Z4492⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5010 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1469 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2319 109),Z3531⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5191 u60 60) u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1736 u42 42),(R (R Z6944 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2506 113),Z3829⟩,⟨⟨Z574,(R (R (R Z5478 u60 60) u86 86) u124 124),Z574,Z574⟩,⟨Z1924,(R (R Z7486 u16 16) u80 80),Z1924,Z1924⟩,Z2768,Z4231⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z5662 u96 96),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u106 Z2180 106),Z3205,Z4588⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5068,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1490 93),Z6535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2359 109),Z3596⟩,⟨⟨Z491,(R (R Z5244 u60 60) u124 124),Z491,Z491⟩,⟨Z1815,(R (R Z7296 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2523 49),Z3880⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5526 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1961,Z7772,Z1961,Z1961⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z4328 u86 86) u96 96)⟩,⟨⟨(R Z1172 u24 24),(R Z5719 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2210,Z3293,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4954 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,Z5788,Z1330,Z1330⟩,(R u106 Z2269 106),Z3357⟩,⟨⟨Z247,Z5121,Z247,Z247⟩,⟨(R u29 Z1555 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2412 109),Z3684⟩,⟨⟨Z536,(R (R (R Z5420 u86 86) u87 87) u96 96),Z536,Z536⟩,⟨Z1838,(R (R Z7447 u16 16) u80 80),Z1838,Z1838⟩,(R u49 Z2587 49),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R Z772 u80 80),(R Z5579 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u39 Z2002 39),(R u106 Z2992 106),(R (R (R Z4411 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4978 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,(R u45 Z2304 45),Z3465⟩,⟨⟨(R u39 Z315 39),(R (R Z5154 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6859,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2475,Z3760⟩,⟨⟨Z558,(R (R Z5455 u86 86) u96 96),Z558,Z558⟩,⟨Z1866,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1866,Z1866⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z936,(R (R Z5640 u60 60) u124 124),Z936,Z936⟩,(R u109 (R u106 Z2110 106) 109),(R Z3050 u124 124),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5023,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1474 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2326 109),Z3540⟩,⟨⟨(R u65 Z434 65),(R Z5213 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 Z1755 106),(R (R Z7075 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2510 113),Z3847⟩,⟨⟨Z581,(R (R (R Z5500 u60 60) u86 86) u124 124),Z581,Z581⟩,⟨Z1943,(R Z7732 u64 64),Z1943,Z1943⟩,(R (R Z2783 u86 86) u120 120),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z1042,Z5678,Z1042,Z1042⟩,(R u106 Z2185 106),Z3211,Z4614⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5091 u86 86) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1501 29),Z6612,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2363 109),Z3616⟩,⟨⟨(R u106 Z498 106),(R Z5259 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1820,(R (R Z7305 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2529 49),Z3884⟩,⟨⟨Z671,(R Z5531 u87 87),Z671,Z671⟩,⟨Z1968,Z7778,Z1968,Z1968⟩,(R u56 Z2843 56),(R Z4349 u86 86)⟩,⟨⟨(R u29 Z1267 29),(R Z5724 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2220,(R (R Z3314 u96 96) u120 120),(R (R Z4724 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4960 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1356,(R (R Z5808 u60 60) u124 124),Z1356,Z1356⟩,Z2275,Z3422⟩,⟨⟨Z267,Z5129,Z267,Z267⟩,⟨(R u29 Z1565 29),Z6834,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2433 u103 103),Z3704⟩,⟨⟨Z543,(R (R Z5429 u86 86) u87 87),Z543,Z543⟩,⟨Z1846,(R (R Z7453 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2591 49),Z4123⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5586 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u56 (R u39 Z2033 39) 56),(R Z3022 u60 60),Z4431⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4993,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1425,(R (R Z6234 u16 16) u80 80),Z1425,Z1425⟩,(R u45 Z2310 45),Z3493⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5178,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2485 u80 80),Z3773⟩,⟨⟨Z562,(R (R Z5462 u86 86) u96 96),Z562,Z562⟩,⟨Z1870,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1870,Z1870⟩,(R u113 Z2719 113),Z4187⟩,⟨⟨(R Z988 u87 87),Z5646,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u106 Z2165 106),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1479 29),(R (R Z6335 u16 16) u80 80),(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u45 Z2332 45),Z3572⟩,⟨⟨Z455,(R Z5221 u86 86),Z455,Z455⟩,⟨(R u39 Z1770 39),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2514 113),Z3866⟩,⟨⟨Z605,(R (R (R Z5507 u60 60) u86 86) u124 124),Z605,Z605⟩,⟨Z1948,Z7737,Z1948,Z1948⟩,Z2787,Z4248⟩,⟨⟨Z1114,Z5701,Z1114,Z1114⟩,Z2189,(R Z3235 u64 64),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1505 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2383 45),Z3620⟩,⟨⟨Z502,(R Z5267 u96 96),Z502,Z502⟩,⟨Z1824,(R (R Z7417 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2549 113),Z4052⟩,⟨⟨Z696,(R (R Z5537 u87 87) u96 96),Z696,Z696⟩,⟨Z1973,Z7797,Z1973,Z1973⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z4358 u60 60) u86 86) u124 124)⟩,⟨⟨Z1304,(R Z5742 u96 96),Z1304,Z1304⟩,Z2235,Z3319,(R Z4906 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19272 ok19272)
