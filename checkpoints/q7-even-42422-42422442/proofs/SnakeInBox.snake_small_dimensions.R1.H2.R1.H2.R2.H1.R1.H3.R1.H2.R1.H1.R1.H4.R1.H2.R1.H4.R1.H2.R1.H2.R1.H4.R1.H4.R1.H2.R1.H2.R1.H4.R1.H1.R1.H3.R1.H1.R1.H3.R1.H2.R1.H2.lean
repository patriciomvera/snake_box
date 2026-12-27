import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s9558 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 135804250415315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 98966046916740) (lf 62129722712141) (lf 98966046916740) (lf 98966046916740)) (node (lf 15772016811) (lf 3522881) (lf 15772016811) (lf 15772016811)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755))) (node (node (lf 7231862348606289805445) (lf 5973385289) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 221203) (lf 202317723713640) (lf 221203) (lf 221203)) (node (lf 131403384938639) (lf 3309923) (lf 131403384938639) (lf 131403384938639)) (node (lf 614467) (lf 13690830912) (lf 614467) (lf 614467))) (node (node (lf 11476770955) (lf 193520556802136) (lf 11476770955) (lf 11476770955)) (node (lf 125905692598437) (lf 16577781943) (lf 125905692598437) (lf 125905692598437)) (node (lf 134702591025331) (lf 14362001475) (lf 134702591025331) (lf 134702591025331)) (node (lf 8560262138234951729288) (lf 828743699054944276) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1171591) (lf 16443547813) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 3358995) (lf 1384489) (lf 1384489)) (node (lf 1107986675685277862) (lf 11275075624) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040648847) (lf 7969822193439333613606) (lf 16040648847) (lf 16040648847)))) (node (node (node (lf 1138823) (lf 135804116164759) (lf 1138823) (lf 1138823)) (node (lf 12282159251) (lf 15906676909) (lf 12282159251) (lf 12282159251)) (node (lf 11068532865973856010252) (lf 3391829) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 94905178124558540946620442) (lf 98962489638964) (lf 94905178124558540946620442) (lf 94905178124558540946620442))) (node (node (lf 10134560903) (lf 778315) (lf 10134560903) (lf 10134560903)) (node (lf 1228942) (lf 16443662547) (lf 1228942) (lf 1228942)) (node (lf 1425576) (lf 3482023) (lf 1425576) (lf 1425576)) (node (lf 1663171) (lf 786496) (lf 1663171) (lf 1663171))) (node (node (lf 42334217707533) (lf 1990885) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239724199943) (lf 2007277) (lf 30239724199943) (lf 30239724199943)) (node (lf 828761849185206420) (lf 12080021520) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1679563) (lf 7969732104954111623176) (lf 1679563) (lf 1679563))) (node (node (lf 149534722342924) (lf 7986798663) (lf 149534722342924) (lf 149534722342924)) (node (lf 12416524455) (lf 3195173) (lf 12416524455) (lf 12416524455)) (node (lf 35737953558581) (lf 98967589650476) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167571) (lf 7969876246530466807864) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 4630814725) (lf 1108004270018969750) (lf 4630814725) (lf 4630814725)) (node (lf 14429905047) (lf 62129856929839) (lf 14429905047) (lf 14429905047)) (node (lf 15906218125) (lf 3318163) (lf 15906218125) (lf 15906218125)) (node (lf 4362575917) (lf 12080382004) (lf 4362575917) (lf 4362575917))) (node (node (lf 1122313) (lf 1720522) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 16443547829) (lf 1368227) (lf 1368227)) (node (lf 12282405043) (lf 3219847) (lf 12282405043) (lf 12282405043)) (node (lf 125907571875973) (lf 117661435084876) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 13758734477) (lf 7047258149) (lf 13758734477) (lf 13758734477)) (node (lf 96218610196615) (lf 3293443) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098979476296204436) (lf 14362001424) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12249124504285601153036) (lf 8781623031379431981064) (lf 12249124504285601153036) (lf 12249124504285601153036))) (node (node (lf 10134659219) (lf 16577781959) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 3391797) (lf 1400875) (lf 1400875)) (node (lf 3825639465) (lf 11543511084) (lf 3825639465) (lf 3825639465)) (node (lf 1089988771729391762) (lf 8781623057767711047736) (lf 1089988771729391762) (lf 1089988771729391762)))) (node (node (node (lf 11074117765) (lf 5973401685) (lf 11074117765) (lf 11074117765)) (node (lf 1261038683465875464) (lf 16040911023) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 11745452199) (lf 3473761) (lf 11745452199) (lf 11745452199)) (node (lf 175926223028284) (lf 112162400469046) (lf 175926223028284) (lf 175926223028284))) (node (node (lf 4899086345) (lf 1585320401457348696) (lf 4899086345) (lf 4899086345)) (node (lf 29140078338053) (lf 65427854778423) (lf 29140078338053) (lf 29140078338053)) (node (lf 8929043885775664726162) (lf 12080144436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630279) (lf 917588) (lf 1630279) (lf 1630279))) (node (node (lf 25839664226311) (lf 16443580645) (lf 25839664226311) (lf 25839664226311)) (node (lf 127004935774343) (lf 3211529) (lf 127004935774343) (lf 127004935774343)) (node (lf 135802102669491) (lf 98967321215016) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663119) (lf 7969822192339821985828) (lf 1663119) (lf 1663119))) (node (node (lf 3556941843) (lf 128108474212521) (lf 3556941843) (lf 3556941843)) (node (lf 11745468587) (lf 3408193) (lf 11745468587) (lf 11745468587)) (node (lf 12416630952) (lf 117659421818926) (lf 12416630952) (lf 12416630952)) (lf 1761367)))) (node (node (node (node (lf 1106053) (lf 119311441748119) (lf 1106053) (lf 1106053)) (node (lf 1237015) (lf 62129722662989) (lf 1237015) (lf 1237015)) (node (lf 1417261) (lf 3547567) (lf 1417261) (lf 1417261)) (node (lf 499739) (lf 98962489475124) (lf 499739) (lf 499739))) (node (node (lf 2617319431) (lf 6510288969) (lf 2617319431) (lf 2617319431)) (node (lf 1220749) (lf 202317723697256) (lf 1220749) (lf 1220749)) (node (lf 1071952929991475342) (lf 3211625) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 680003) (lf 7516880960) (lf 680003) (lf 680003))) (node (node (lf 13624254603) (lf 106994141370981130044981282) (lf 13624254603) (lf 13624254603)) (node (lf 99517145063557) (lf 16577650871) (lf 99517145063557) (lf 99517145063557)) (node (lf 134702322573461) (lf 786499) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663051) (lf 828743703551475732) (lf 1663051) (lf 1663051))) (node (node (lf 1433743) (lf 7449944167) (lf 1433743) (lf 1433743)) (node (lf 31338833174565) (lf 3391763) (lf 31338833174565) (lf 31338833174565)) (node (lf 1107986675685277846) (lf 11275206696) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 130855441318030) (lf 8560262118987189125158) (lf 130855441318030) (lf 130855441318030)))) (node (node (node (lf 1204363) (lf 135804116066455) (lf 1204363) (lf 1204363)) (node (lf 14429642899) (lf 15906480301) (lf 14429642899) (lf 14429642899)) (node (lf 11611234445) (lf 3359063) (lf 11611234445) (lf 11611234445)) (node (lf 1466539) (lf 12080283700) (lf 1466539) (lf 1466539))) (node (node (lf 11208351879) (lf 680011) (lf 11208351879) (lf 11208351879)) (node (lf 303139) (lf 16309182643) (lf 303139) (lf 303139)) (node (lf 1409192) (lf 3539313) (lf 1409192) (lf 1409192)) (node (lf 1728707) (lf 917568) (lf 1728707) (lf 1728707))) (node (node (lf 11610988683) (lf 1990891) (lf 11610988683) (lf 11610988683)) (node (lf 56628540203047) (lf 1999084) (lf 56628540203047) (lf 56628540203047)) (node (lf 1098979476296319140) (lf 12214255632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925323) (lf 7969822176946659196936) (lf 1925323) (lf 1925323))) (node (node (lf 149534722342920) (lf 16040927463) (lf 149534722342920) (lf 149534722342920)) (node (lf 12416524453) (lf 3162407) (lf 12416524453) (lf 12416524453)) (node (lf 3825655861) (lf 94563637657644) (lf 3825655861) (lf 3825655861)) (node (lf 5839151123) (lf 7969885253729721565240) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 9463472261) (lf 1108003719927611542) (lf 9463472261) (lf 9463472261)) (node (lf 963870385950048390) (lf 1958123) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1062944631225090188) (lf 3375457) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4362592311) (lf 12080513076) (lf 4362592311) (lf 4362592311))) (node (node (lf 1140924423) (lf 6510321749) (lf 1140924423) (lf 1140924423)) (node (lf 1400995) (lf 134706416615604) (lf 1400995) (lf 1400995)) (node (lf 12148170899) (lf 3416479) (lf 12148170899) (lf 12148170899)) (node (lf 1026932878649893058) (lf 13690994764) (lf 1026932878649893058) (lf 1026932878649893058))) (node (node (lf 918828891447050372) (lf 7852564517) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (node (lf 1499191) (lf 786448) (lf 1499191) (lf 1499191)) (node (lf 130305886822541) (lf 7969822179145682452492) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 14161207443) (lf 16577781927) (lf 14161207443) (lf 14161207443)) (node (lf 3020251147) (lf 3424567) (lf 3020251147) (lf 3020251147)) (node (lf 4362543145) (lf 98967723868206) (lf 4362543145) (lf 4362543145)) (node (lf 102762974726248130400632900) (lf 8781695132953935151192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)))) (node (node (node (lf 13221601413) (lf 6510288983) (lf 13221601413) (lf 13221601413)) (node (lf 1261056277933637652) (lf 1958063) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 11745452175) (lf 3490145) (lf 11745452175) (lf 11745452175)) (node (lf 175926223028280) (lf 12214501430) (lf 175926223028280) (lf 175926223028280))) (node (node (lf 79791760605864921497911300) (lf 1585320401457348696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 16577880279) (lf 55528894341157) (lf 55528894341157)) (node (lf 93089501971846011145191444) (lf 12214362166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430052551) (lf 14362083414) (lf 14430052551) (lf 14430052551))) (node (node (lf 11745222795) (lf 15906676933) (lf 11745222795) (lf 11745222795)) (node (lf 8486285992611741450374) (lf 3457297) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135802102669479) (lf 100066832859176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1958031) (lf 8560262117887677497380) (lf 1958031) (lf 1958031))) (node (node (lf 5704687637) (lf 109412288176133265261412394) (lf 5704687637) (lf 5704687637)) (node (lf 11611234443) (lf 3440961) (lf 11611234443) (lf 11611234443)) (node (lf 12416614568) (lf 11677728814) (lf 12416614568) (lf 12416614568)) (lf 103366625961301253300994070)))) (node (node (node (node (lf 1138821) (lf 135804250415255) (lf 1138821) (lf 1138821)) (node (lf 5838659603) (lf 62129722466349) (lf 5838659603) (lf 5838659603)) (node (lf 11068532857727317475340) (lf 3391821) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1007677) (lf 12080119860) (lf 1007677) (lf 1007677))) (node (node (lf 4764803079) (lf 1777878) (lf 4764803079) (lf 4764803079)) (node (lf 1212556) (lf 7986913395) (lf 1212556) (lf 1212556)) (node (lf 11745468585) (lf 3359083) (lf 11745468585) (lf 11745468585)) (node (lf 1614019) (lf 688192) (lf 1614019) (lf 1614019))) (node (node (lf 909820592747806859) (lf 1892581) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 99517413499013) (lf 1112522164304265398) (lf 99517413499013) (lf 99517413499013)) (node (lf 134702591025301) (lf 11274616848) (lf 134702591025301) (lf 134702591025301)) (node (lf 7181279307) (lf 972885277557686299) (lf 7181279307) (lf 7181279307))) (node (node (lf 9346855575561) (lf 7047274535) (lf 9346855575561) (lf 9346855575561)) (node (lf 22542605918217) (lf 3424537) (lf 22542605918217) (lf 22542605918217)) (node (lf 1107986125593821334) (lf 95669054717996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1679561) (lf 8707836071577133973542) (lf 1679561) (lf 1679561)))) (node (node (node (lf 7158066364012550996100) (lf 1108004270019068102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282159239) (lf 1067481769849749676) (lf 12282159239) (lf 12282159239)) (node (lf 15906218155) (lf 3359067) (lf 15906218155) (lf 15906218155)) (node (lf 1458346) (lf 963869282746941492) (lf 1458346) (lf 1458346))) (node (node (lf 11208417415) (lf 104576584825608356753915930) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 2007157) (lf 319523) (lf 319523)) (node (lf 3691421747) (lf 3449251) (lf 3691421747) (lf 3691421747)) (node (lf 55531042086981) (lf 13422461000) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 11610988677) (lf 8929278100447367282850) (lf 11610988677) (lf 11610988677)) (node (lf 88859811120682653817520134) (lf 2023663) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098979476296319124) (lf 524304) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1663115) (lf 8560262102494514708488) (lf 1663115) (lf 1663115))) (node (node (lf 149534722326536) (lf 16577798375) (lf 149534722326536) (lf 149534722326536)) (node (lf 12416524425) (lf 3391789) (lf 12416524425) (lf 12416524425)) (node (lf 4362543159) (lf 112161729380396) (lf 4362543159) (lf 4362543159)) (node (lf 16309215443) (lf 8560262128882793775160) (lf 16309215443) (lf 16309215443)))) (node (node (node (lf 10000343173) (lf 1777753) (lf 10000343173) (lf 10000343173)) (node (lf 3825393673) (lf 16040943791) (lf 3825393673) (lf 3825393673)) (node (lf 1433647) (lf 3408225) (lf 1433647) (lf 1433647)) (node (lf 4362592303) (lf 918834384642506806) (lf 4362592303) (lf 4362592303))) (node (node (lf 1140924421) (lf 6510321741) (lf 1140924421) (lf 1140924421)) (node (lf 1466531) (lf 2023543) (lf 1466531) (lf 1466531)) (node (lf 16308936883) (lf 3383707) (lf 16308936883) (lf 16308936883)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276))) (node (node (lf 1171471) (lf 6778560549) (lf 1171471) (lf 1171471)) (node (lf 100616656707719) (lf 3514795) (lf 100616656707719) (lf 100616656707719)) (node (lf 93694038668630720082395158) (lf 94569274638376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1062962225558880396) (lf 7969822180245194080270) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 945853788350218387) (lf 1908841) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7181017131) (lf 3391803) (lf 7181017131) (lf 7181017131)) (node (lf 101717107974313) (lf 100067235512366) (lf 101717107974313) (lf 101717107974313)) (lf 102762089264516544363790356))) (node (node (node (lf 11074183301) (lf 5973401673) (lf 11074183301) (lf 11074183301)) (node (lf 1261056277933637640) (lf 62129856946281) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16040452267) (lf 3514795) (lf 16040452267) (lf 16040452267)) (node (lf 175926223011896) (lf 117659958689846) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 110512261111941) (lf 193520556818524) (lf 110512261111941) (lf 110512261111941)) (node (lf 88255274378863047984037892) (lf 16577880247) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 93091568025198314593337364) (lf 548928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8486466154191170060422) (lf 14362214486) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 1171595) (lf 15906676901) (lf 1171595) (lf 1171595)) (node (lf 8486322021408760414342) (lf 3490065) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 135801968320663) (lf 11274813480) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040681671) (lf 8707836070477622345764) (lf 16040681671) (lf 16040681671))) (node (node (lf 12147925139) (lf 1071986469458493610) (lf 12147925139) (lf 12147925139)) (node (lf 15772000427) (lf 3473729) (lf 15772000427) (lf 15772000427)) (node (lf 516157) (lf 11677859886) (lf 516157) (lf 516157)) (lf 103367511432038939215151126)))) (node (node (node (node (lf 1204357) (lf 135804116164807) (lf 1204357) (lf 1204357)) (node (lf 5838921751) (lf 15906726061) (lf 5838921751) (lf 5838921751)) (node (lf 11068532865973856059404) (lf 3539277) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 516139) (lf 112162266251316) (lf 516139) (lf 516139))) (node (node (lf 9597689991) (lf 778333) (lf 9597689991) (lf 9597689991)) (node (lf 1237135) (lf 16577896691) (lf 1237135) (lf 1237135)) (node (lf 1425580) (lf 3457393) (lf 1425580) (lf 1425580)) (node (lf 1630403) (lf 14362001472) (lf 1630403) (lf 1630403))) (node (node (lf 1155085) (lf 1925349) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 1007723) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 134702322458773) (lf 11677319184) (lf 134702322458773) (lf 134702322458773)) (node (lf 5167996939) (lf 972885279906660420) (lf 5167996939) (lf 5167996939))) (node (node (lf 1224988445433233416) (lf 7449927719) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31338833174537) (lf 3178789) (lf 31338833174537) (lf 31338833174537)) (node (lf 1515577) (lf 810742497369554988) (lf 1515577) (lf 1515577)) (node (lf 1671368) (lf 8781623047872106397734) (lf 1671368) (lf 1671368)))) (node (node (node (lf 2483101701) (lf 972895731106496662) (lf 2483101701) (lf 2483101701)) (node (lf 14429642887) (lf 1957999) (lf 14429642887) (lf 14429642887)) (node (lf 15906218149) (lf 3391835) (lf 15906218149) (lf 15906218149)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925))) (node (node (lf 13355901063) (lf 1728715) (lf 13355901063) (lf 13355901063)) (node (lf 1351843) (lf 16443662517) (lf 1351843) (lf 1351843)) (node (lf 3557187603) (lf 3187075) (lf 3557187603) (lf 3557187603)) (node (lf 46734412128261) (lf 13422559304) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 13758472325) (lf 1876069) (lf 13758472325) (lf 13758472325)) (node (lf 100617059377319) (lf 2015470) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098977826827436180) (lf 688144) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 42336231399437) (lf 8707836055084459556872) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 82814444134824463330082835) (lf 16040911015) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118005452542083208) (lf 3522861) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4362543157) (lf 117659287601196) (lf 4362543157) (lf 4362543157)) (node (lf 14430134419) (lf 8707836081472738623544) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 10000375941) (lf 53332287348821) (lf 10000375941) (lf 10000375941)) (node (lf 3825377289) (lf 1958119) (lf 3825377289) (lf 3825377289)) (node (lf 61026049777679) (lf 3440993) (lf 61026049777679) (lf 61026049777679)) (node (lf 1441187619047702584) (lf 12214337590) (lf 1441187619047702584) (lf 1441187619047702584))) (node (node (lf 2751602697) (lf 6510338135) (lf 2751602697) (lf 2751602697)) (node (lf 1351717) (lf 65428660084791) (lf 1351717) (lf 1351717)) (node (lf 16308953267) (lf 12080021539) (lf 16308953267) (lf 16308953267)) (node (lf 1026932878448541828) (lf 786516) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 25839664226315) (lf 15906709733) (lf 25839664226315) (lf 25839664226315)) (node (lf 127005875314855) (lf 3547567) (lf 127005875314855) (lf 127005875314855)) (node (lf 93696104730989123407855638) (lf 95668786282536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1958091) (lf 6789140490831622602772) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 13282128667113555558440) (lf 1220629) (lf 1220629)) (node (lf 7181033515) (lf 3375425) (lf 7181033515) (lf 7181033515)) (node (lf 12416630964) (lf 112161863598126) (lf 12416630964) (lf 12416630964)) (lf 102762974726248130400632852))) (node (node (node (lf 13221666949) (lf 6510288981) (lf 13221666949) (lf 13221666949)) (node (lf 1261056277933621256) (lf 202317723713644) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16040452239) (lf 3539297) (lf 16040452239) (lf 16040452239)) (node (lf 565315) (lf 12214599734) (lf 565315) (lf 565315))) (node (node (lf 9597722763) (lf 193520556818520) (lf 9597722763) (lf 9597722763)) (node (lf 99517413531813) (lf 16577781975) (lf 99517413531813) (lf 99517413531813)) (node (lf 101716973740181) (lf 688195) (lf 101716973740181) (lf 101716973740181)) (node (lf 1646665) (lf 917600) (lf 1646665) (lf 1646665))) (node (node (lf 11745222791) (lf 16443547845) (lf 11745222791) (lf 11745222791)) (node (lf 8486322024707295297670) (lf 3522833) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 828762948696850582) (lf 112161460944936) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 13624729743) (lf 8781623046772594769956) (lf 13624729743) (lf 13624729743))) (node (node (lf 12147925125) (lf 1941613) (lf 12147925125) (lf 12147925125)) (node (lf 11745452171) (lf 3506497) (lf 11745452171) (lf 11745452171)) (node (lf 499763) (lf 819754094670823476) (lf 499763) (lf 499763)) (lf 103367511432038939215052822)))))
set_option maxRecDepth 524288 in
private def p9558 : Prog := (q (q (ReplayFast.packedGroup 6 0xc0400b80a500fe01f402d802703160a6c06882df001b06a4006402781ae0c0400b80a500fa01fc02d80d30596009c196818d01fe02a40d481b5005e08940a6810f017a0a340f3825b0381005e069813f01ae009c05180eb0316018c0de829b021e0b8400b803e81d703ac0a740d3827e035c1808027055e0ac416481a901a602940a2814300fe01f40a382c5023205e408540d386020abc15881a90202062c031829b01a6048a080c1a9031a0b1407f811d02360b3c05482bf021e014e080830500a5010e0d48131065a0c04158818100860a64167413f804e04aa090c1e30376079a02dc1a900b50406004800300a5034e0698100822308841d7410f80c60b6414d81bd064207940bd410b801a03fc0c6408d811a02240064017802e00640a840fd85ba05f206ec0dd0151035e0138126819707bc11840c380fe030a064c077013d031e0c88198805f00bc04940b582620632059c0cb0192092a02fc037013100ae098831a805304c4014802b02c5009e02f8125004e0b2c05980b5021a063205ac13f02220292059c02705960a1c144805f017e052c0a880b5026a04c4099807700fe0ea4090817d05f60b9401681a9049a031c07780310132020c192402780be049401381450282042c0524027804e017c18081a901ad009e16483a90242017c0be82fd05a606a415882af017e00b418080b30316044c13b802701de09d408783be81af04c407e80d6821f0a84147810e816702fc0a4831d031a03f403e824d016605e601380ef018f09ac06340d782620ac40c082db01ad043e167826d04fa060207cc27501dd017e02f81790251037602a80688163023404482f480bf0c0409480f900be090409a81a901ba0b2c1448287021e0a541268151059e09cc03f80b081bb06a4120805f01f20c041588143052a0294167804d00b603740544045809601120afc1e1042100a6098815e804f00a4013432580ba02a2190c1c903c5031e13682ce805709cc01580c6863b031403f814884ef013413b4305800e024a13bc0a300960c140a44161837e09da06bc0d702c1035604680d485cf0864173431b8122058a110c221076d0b8e16182ce852b0a6414a82e282030b2c0c0810104f9036614b80d9059e09b407740c381860522058c1a9049a016c14c8122805b02c401682ce86130a6c18440fd81fa0632035c2d500d50c4602880a480bb018402e405f8266090202dc05f00b50c3e10c83b6861b01f403f800c824305b41cf40df835608c202ec05d001902c606f80b1005602a2016c121016200b4054405b80b60032068c05f01a2048a184c2cf01f2018c16c812501bb0374091427d839609f2182c13300190b8e1208301026a093216dc2c105c50b5616a82fe808704c416d403f80a600fc02180a885b70b0415e82c586020b6c0c64249826a0632122c249048a0b12181c18d060203f412642f5835202ca005c00b0125009e01380a885c70af412642c782e605f211fc11301f204a2027c25f009d028611b823e80df0284037422d858e08b206dc0a101b5074e12f81d2847b08d411e41a7819e057a027c04f034d0b6603180a885a3024405442558436089a11fc21705cd074e00f81a4829b00a41fb40eb81d605320cec25b0036074a05ec257051900ee0ce80bc80230954008803b0179051e00e814682ab064c0aa8197832e0b6417d41b58116023c0064147828e0b8a0c0c2af05620932084c2d1063d013e12f823f036a013c05241058212060408241f783d208640fb42e384c202ba170c0e902450b7e0e680448567098412e82ca84df01dc0fa424b800207c206ac0d502bd052e05f814a824300ac09042478496091c159423f803e08fa0efc1df04610486090826f064d06ce11d81b30629074e0e981a485b70404126417985ae05e203ac13300e9010e004804280e706a403940b181620cba128c0ab04a1055e0b4815685a30c0c16f427b863a0c6a000c311000109c619482da83670ccc0d941898666062206dc33301b5090e1998304845b0cd411641b7866a06da037c33500dd08b6192827a83e30c8412141b7861a08b20d9c30f0459062617a818880df0b8403740db85c601ba000c2d10001031e05880da815f02bc06341a5834a06da09cc0b5027106ae0d581f0834f06940d940dd805a03720bdc271034d0576076817a81bb02c40ae80dc85530ccc1844073855208c403981f0819b02b406640df805a02c40ae80de837b0a6c16741a7834e00bc10581bc836b06940da432d82020632085c10b0319080e1018230847f069411f42f383760832177c30305dd05660ac818c85d301c4040403f807e014a06fc27301bd0b6619682f2816702cc07d800c807700ec174833105b102f605580bc85530aa4118420986360c7417f40438016010c049820904610b9619682e484a3094405e4137826e06321fcc01f01010fde038809286470c8c19882e8854f0a9c162411982320632197c0df04de09cc16740dd84e60372193c0b101bd0c2e19a830a85db0ccc17642d385a60c9a180c0b3016a0632178c28b0595055e0c9815685bb0bfc03482d585aa0b7209ec13d05f20bae19982f0835306a40d5823085cf07a40fe42d78262090607c818c82af04b40ab423f84be06d20cec2e7065e0baa0cdc2d7060105f60ce817d0335089e1208227047d0fd60b681930335) (ReplayFast.packedGroup 6 0x611a821b046e08ec18c82d302f209c418a82a906260c2c19b838b03d206cc0e3802d00d2042402c8095012e034c0fe806f000202b2026c345017e0d2201ec2c702fa05bc02680fb06aa00f41b4404d868a0d2401ec0b501fe00f2024c36501f60d1a022c163023d008e163811f008a05bc1b9401586c602fc1c94005800a0d3411a800b00a6019411b822706260c541858243002a0b640de8083056a07f4050822b06d601240e88285074500560938005846a008c10d82370472001402682970526005408e80b1021a092200ac28f06320b4c18a82a900290136011821b046a08dc11c831306160b3c15a8397010e02841d24005846a008c10d823704720c54154800b000a075c0518231011201cc0d582cb021a04da00ac3ab002a0ab400ec13f053d001616781690582034416582ad002a04c4158814080070014001804d003901860b7811e800307d413482a50001011616b80bf06ad00b602381cf005900fe02482850546041401f806c807b04c40ba80c3011a069a00ac38501ae0e92005c01500160b640de829b00c60484045808f041608140f381cb039a0034028812b036200f413c81c0805b09bc05240238016014a010c16d073100060d781ad0001007e0ca80c6803b04e40524019815e007400c80a48027004c09140158016049a008c231017a0632005c00b002a031410081070151002e00a80a900c2002c089815f009e007c008820f03de02ea008c15f058602a4005801f041e07bc0528011037e079a00fc20703bd005609a809f037606fc01080710016044c01182c30023040c1848045005a01fc00a801d003e05dc07283e107b20fa41f583cb01c60042011c09f004201c417981ed03760114167807f004605540c0409f809e079a010c04b0149002e01080750016085418480cd01520b44025816b02ee00b40528159003a04a404f80ef059e05440aa80e70461033618480a700ba01340ac80a501d200740bb802d019a027e15d82bf00a202c40aa80ef047d002e010809f01520b44025816b01ca05dc0ac800b026b080c065c20503ae0b3a04fc061013e02ec0ec80ca813f008404f80e9814a029c17182c3030e0a5c0a4804503da007405880e8813f029c1138317061201d40728177005a027c062c0a3059d027e052807705ca0aec15f8051016205541658261047e03bc018809e80eb0a1c12382ca804301d4027801b008a0134062807f02b20082022c045026903960b280e5072d0596072816f0701058e0b683748227087c1a740e9822608fc0c5816501d2058a025c04b02f5061e0f7814880bb01740f781df041d06061fc801503810426113810900d905ee026813282d7022c0998081009602920acc04d02470054052410783b208c205dc04b0175011602e808f02660bd402240d582160eea064c0c9014902ee026800c817302e405d800080a70eec1d3805301aa0ef41a8836f01f6043c1d840fb832208d40248285020e08f411481d1060e066c17780fa820f064418a831f05da066c07dc0b3030e031a06ac3a700a60de41b78195018e0bfc13d810b044d02ce0248285020d014e184805281630a2414380b280a70eec1d3816b00a604c405a80bf0216047c0b3831d005302c401480a880a7014c0ac40bf82ea02fc09880b50246035418e80fb00fa00320bcc29105020a7a0b5c16b02b3042c08f400180020562029c16f071d00ae015805282b300ac0f8400180560002078c0f102b105ae0b6839c808b07340224169857a0b3a015c02b0685057e06680a882af01440e0815584b2095c165402b8056087c19f414983be084a015c34302920cf408f816702de05b40158338829305241a0402b86760b0c015407583de022c03e80748293052419f401b8036029400f81d3034a096c1654149868608dc0fc8233033e068c0d08149044a0c4c18a82a903ea07cc03b82ad014a0b2c0ce83c7078a06da0a1c087004d04fe13f82ca81cf07b4011405b80b602a2072c16b02da0e12071c0e3079603941ec40e381c6039c1e440238602008a028c30100a1046e180811a823b0c0408e4139860204fa068c30101a10236180808c826b0c0409c405d8602017202dc30100b504ce180813481670c04099400d86020032049c265001d001e0038003012502b610b814280a702b405940098012014a013c18f004d02de0c780b682a308bc0ee820c828b05140bb40cd82be0b3a028c2bf057604ca027c1c905160bc402881e5009e075201dc2d500d9008e14b82930265003e00780e5004600ec0664149846608ea0a1c1e9046e07ea00dc01b033a069412f82ca823706a408d414183520c0a08ec1a9023904fe0d4830c81a306a4068408d8352023209cc1a9064901760d4805c826b06a40da413383520932091c18b029100961ac816f06b900460128010823f089c104817c823b060416540df826604d406f411b85b60b3a08cc21f04460eb2085c21b043e0ed2035c06b02f9019610d83a680170f541e5806507a50026004800a804f064c0134101871208641c640f9831e06441b340eb831e066206bc07b03ed034e04b81f6804f05a401340d1850e0a2416d40bd855607bc09c40b7825a05a40aa40a383b602a201fc031016e03e2017c11f024d009e0cb8156802f035c180813f002e04c40ba80d5034e0634061808901fe003200bc13f01ae)) (q (ReplayFast.packedGroup 5 0x9c4169804d001e043c034400f816603c401f400b807a005c0098127020601bc03a8019051e0b3c171811b01a2002c112824f02aa030400780ed07de0a741f6400f82a600741f683db079a056c1f18267001d00760a9829d04c60fbc1ee83cf02b6003c1f24019824e00f400b807500de040c0098153003a006416782e30236002c112824f02aa03041f883f307be056c0ae83e701260f4200ec01d0656066c0be802880330b2400681db0152075c00c4013802e004c0248045005200dc035817d004a015417d804701520b94052808300ee007a00ac021002a0272018c07b00c100b600b8064804b00ec0be4021843a00b200fc17300bd00260c78008803702ac05c4015807200b2009c02502e605c402d4011810a04bc03c81eb01b5003602781e7009e006c00b81bb00420244045808f003e00c410180110382005400980a500820032018c1bb039a04cc00980cb0381007e0538083005201bc0aa8031045e072c02881bd003e05f417d82e5013601dc052804b024d00c611880e703c50086027801b002e0b64054803103b2076c11882cf0402008403a8126806300a4037804502fa0bec17282fd04e202a402a80310026019c02e8047042a0322027c10f009e049a00fc21505e6007a037c02902de016600b805880030004080406980020eca032c00106fd018e000839e80c300041db405b80020e0a02cc001072101360008370809300041b0404580020d4a021c00106f500f600083be805b00041d7402980020ea2011c00101f100860dd81570421005e00080168017042c005401f8232044200ac1810101000600a8000803301cc1654015821e049c027800080170c3c06a400982de04f4075400585660062001c1c505220a0407b822c8003000c000800b00a6086c0028009074100161ca8021000900260b6811e800b047c1ca40038002002c0048131016a014c12a831f03360e84002804304820cb407f82cb051a09740a7807f00fa000a002c01506ee02fc0024015858e0d7a004c0010016014c10d83a100c20e1a002c01f06d9000e046805a8003000411a800b000a014c10d823704760c7c0cd83130616000c00a82d9037a0a6c0318083056a07fc17381b903c607340e580230012001c12280a5051a01c40a682cb001a0a9c0a2814701b204aa011c03d07710056024837c8007000408a812680030c2411a800b000a014c10d823704760c7c0cd800100460112000c23500a6086c11b823b063e066c18a82a9032a0b1c075817d07ea06640b3818502fe060c000834b01ca0d6c1cd81e90366070c01680df0212052c15680d28003059c00a804d000202fc00180290169) (q (ReplayFast.packedGroup 3 0x20c052804701b9000e034800b002e001c02c8043007a05f417b800305f20034029801105fa0b4c1388001014a011c07e806d00ae00d40318143016e0adc08b802b05060a7a003c00b01c9000603b8017001a014c00580e5000e016c016817d010e0bec17280010135001e0058063000e004c07080170016039403b800d00a600f4014812d010e02a40be8193004e0be417e82fb056a0ae417582d305ca0b3c00a8099051e00d401782a102060022003c0170016003400382e88013063c004813b04a6094419181608017002c00782cd0379003e01e804500de002c014817d059e004c0678017024a008c17c82ed05fa) (ReplayFast.packedGroup 2 0x114014800300b2005c00380310016005c0bb8001002605f417c800d00a600440c782fb05ca0f041e18125000a0f5c031804d010e04b40c981430132062415b82b9006603d4079801a800700040018311024d000e00b800702fa0bf413880010006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9558 : (runProg 5 (evenMask 217) (s9558,get4 s9558 0) p9558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h88 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u128 (R u104 (R u88 Z2886 88) 104) 128)
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s9558 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2218,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z509 u76 76) u106 106),Z2737,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1083 93),Z3619,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u29 Z1470 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩⟩,⟨⟨Z87,(R u12 Z2257 12),Z87,Z87⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1193,Z3773,Z1193,Z1193⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z2461 u16 16) u40 40) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z922,(R u127 Z3043 127),Z922,Z922⟩,⟨Z1337,(R (R Z4683 u60 60) u124 124),Z1337,Z1337⟩,⟨Z1868,Z6189,Z1868,Z1868⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R u113 Z2557 113),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z989,Z3401,Z989,Z989⟩,⟨(R Z1408 u95 95),(R (R (R Z5409 u60 60) u112 112) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u103 Z2022 103),Z7581,(R u103 Z2022 103),(R u103 Z2022 103)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2231,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z550 79),(R u126 Z2778 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1121 u24 24),Z3708,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u29 Z1483 29),(R (R Z5633 u106 106) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩⟩,⟨⟨(R u65 Z116 65),(R u45 Z2303 45),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u113 Z2927 113),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),Z3830,(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z263,(R u113 Z2508 113),Z263,Z263⟩,⟨Z953,(R u128 (R u126 Z3195 126) 128),Z953,Z953⟩,⟨(R Z1354 u94 94),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6799,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u49 Z2589 49),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1020 88),Z3489,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1414,(R (R Z5440 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2084 45),Z7690,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2240 u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z557 79),Z2791,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1137 88),Z3756,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u29 Z1502 29),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨Z141,(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),Z141,Z141⟩,⟨(R u113 (R u65 Z872 65) 113),(R u126 Z2990 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1281 93),Z3868,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1754,(R (R Z5804 u60 60) u124 124),Z1754,Z1754⟩⟩,⟨⟨(R u78 Z293 78),(R u49 Z2526 49),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z968,Z3325,Z968,Z968⟩,⟨(R Z1359 u94 94),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z1948 u40 40),Z6865,(R Z1948 u40 40),(R Z1948 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),(R u113 Z2615 113),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1042,Z3564,Z1042,Z1042⟩,⟨(R u12 Z1427 12),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2133 u106 106),Z7714,(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u12 Z2246 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u12 Z586 12) u16 16),(R u127 Z2831 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u88 Z1175 88),Z3761,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5677 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z2457 u16 16) u40 40),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z900,Z3019,Z900,Z900⟩,⟨Z1304,(R (R Z4459 u60 60) u124 124),Z1304,Z1304⟩,⟨Z1765,(R (R (R (R Z5847 u60 60) u106 106) u120 120) u124 124),Z1765,Z1765⟩⟩,⟨⟨Z306,(R u113 Z2550 113),Z306,Z306⟩,⟨Z972,Z3352,Z972,Z972⟩,⟨Z1390,(R (R Z5349 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7515,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩⟩,⟨⟨(R u12 Z462 12),Z2670,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1070 93),Z3615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5574 u60 60) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,Z2189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2219,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z512,Z2746,Z512,Z512⟩,⟨Z1095,Z3620,Z1095,Z1095⟩,⟨(R u29 Z1471 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩⟩,⟨⟨(R u1 Z91 1),(R u12 Z2260 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1200 u95 95),Z3794,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5734 u96 96) u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z227 65),(R u49 Z2505 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z923,(R u127 Z3044 127),Z923,Z923⟩,⟨Z1343,(R (R (R Z4699 u60 60) u112 112) u124 124),Z1343,Z1343⟩,⟨Z1871,Z6191,Z1871,Z1871⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R u49 Z2576 49),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z991,Z3403,Z991,Z991⟩,⟨(R Z1409 u95 95),(R (R (R Z5412 u60 60) u120 120) u124 124),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R (R u103 Z2029 103) u111 111),Z7612,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2235,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z551 79),(R u126 Z2780 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1124 88),Z3716,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u93 Z1493 93),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u45 Z2306 45),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2939 113),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),Z3832,(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5747 u60 60) u96 96) u120 120) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u78 Z281 78),(R u113 Z2515 113),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z954,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z954,Z954⟩,⟨(R Z1355 u94 94),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6832,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u113 Z2602 113),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1026 88),Z3498,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u12 Z1416 12),(R (R Z5457 u96 96) u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2096 45),Z7698,(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2241 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z562 u76 76),(R u127 (R u103 Z2827 103) 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1146 u94 94),Z3758,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u29 Z1554 29),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩,⟨⟨(R u12 Z146 12),(R u45 Z2330 45),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2996 u106 106) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1286 93),Z3875,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1759 u106 106),(R (R (R Z5808 u60 60) u112 112) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩⟩,⟨⟨(R Z296 u72 72),(R u49 Z2531 49),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z969,Z3335,Z969,Z969⟩,⟨Z1360,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z1360,Z1360⟩,⟨Z1969,Z6985,Z1969,Z1969⟩⟩,⟨⟨(R u65 Z447 65),(R u113 Z2616 113),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1050 29),Z3575,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u12 Z1430 12),(R (R Z5518 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2157,Z7819,Z2157,Z2157⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u12 Z2249 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u12 Z588 12) u16 16),(R u127 (R u103 Z2833 103) 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u88 Z1177 88),Z3762,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5690 u60 60) u106 106) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z164,(R (R Z2458 u16 16) u64 64),Z164,Z164⟩,⟨Z901,(R u127 Z3037 127),Z901,Z901⟩,⟨Z1328,(R (R Z4503 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u103 Z1796 103),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩⟩,⟨⟨(R u79 Z340 79),(R u113 Z2554 113),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z985,Z3395,Z985,Z985⟩,⟨Z1395,(R (R Z5360 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7546,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩⟩,⟨⟨(R u12 Z475 12),Z2705,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1076 93),Z3616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z5578 u60 60) u112 112) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,Z2211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2225,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u12 Z516 12),Z2750,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1118 u24 24),Z3672,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u29 Z1472 29),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R u49 Z2895 49),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u88 Z1228 88),Z3801,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z244 u77 77),(R u113 Z2506 113),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z926,(R Z3049 u124 124),Z926,Z926⟩,⟨Z1349,(R (R (R Z4796 u60 60) u72 72) u124 124),Z1349,Z1349⟩,⟨(R u45 Z1879 45),Z6541,(R u45 Z1879 45),(R u45 Z1879 45)⟩⟩,⟨⟨Z354,(R u49 Z2579 49),Z354,Z354⟩,⟨Z992,Z3434,Z992,Z992⟩,⟨(R Z1412 u95 95),(R (R Z5428 u60 60) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7613,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2236 u111 111),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z555 79),(R Z2783 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1125 88),Z3733,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R Z5638 u112 112),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z128 65),(R u45 Z2312 45),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1255 29),Z3861,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1729,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1729,Z1729⟩⟩,⟨⟨(R u78 Z290 78),(R u113 Z2521 113),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z960,(R u128 (R u127 Z3242 127) 128),Z960,Z960⟩,⟨(R Z1356 u94 94),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6863,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u113 Z2603 113),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1032 88),Z3528,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u12 Z1419 12),(R (R Z5478 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2121 109),Z7712,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u12 Z573 12),(R u127 Z2828 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1148,Z3759,Z1148,Z1148⟩,⟨(R u29 Z1555 29),(R Z5654 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩⟩,⟨⟨(R u12 Z152 12),(R u45 Z2331 45),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2999,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1287 93),Z3881,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1762 u106 106),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩⟩,⟨⟨Z300,(R u49 Z2532 49),Z300,Z300⟩,⟨Z970,Z3337,Z970,Z970⟩,⟨Z1381,(R (R Z5324 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z1975 u110 110),Z7121,(R Z1975 u110 110),(R Z1975 u110 110)⟩⟩,⟨⟨(R Z455 u77 77),Z2628,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1051 29),Z3591,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1441,(R (R Z5529 u60 60) u124 124),Z1441,Z1441⟩,Z2158⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u12 Z2251 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u12 Z590 12) u16 16),Z2841,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u88 Z1178 88),Z3763,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5695 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩⟩,⟨⟨Z183,(R (R (R Z2459 u16 16) u40 40) u64 64),Z183,Z183⟩,⟨Z906,(R u127 Z3038 127),Z906,Z906⟩,⟨Z1330,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1330,Z1330⟩,⟨Z1815,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1815,Z1815⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R u113 Z2555 113),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z986,Z3397,Z986,Z986⟩,⟨Z1406,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1406,Z1406⟩,⟨(R u103 Z2015 103),Z7547,(R u103 Z2015 103),(R u103 Z2015 103)⟩⟩,⟨⟨(R u78 Z491 78),(R Z2731 u125 125),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1077 93),Z3617,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u29 Z1468 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2229,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z522 12),(R u126 Z2769 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1119 u24 24),Z3679,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩⟩,⟨⟨(R u65 Z115 65),(R u45 Z2297 45),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u113 Z2921 113),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),Z3829,(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z247,(R u113 Z2507 113),Z247,Z247⟩,⟨Z934,(R u45 (R u29 Z3125 29) 45),Z934,Z934⟩,⟨Z1353,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1353,Z1353⟩,⟨(R u45 Z1880 45),Z6543,(R u45 Z1880 45),(R u45 Z1880 45)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u49 Z2588 49),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z997,Z3488,Z997,Z997⟩,⟨Z1413,(R Z5438 u112 112),Z1413,Z1413⟩,⟨(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),Z7614,(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2237 u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z556 79),Z2787,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1134 88),Z3735,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u29 Z1501 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨(R u65 Z129 65),(R u109 Z2322 109),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u126 Z2979 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1260 29),Z3866,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1730,(R (R (R Z5780 u60 60) u112 112) u124 124),Z1730,Z1730⟩⟩,⟨⟨(R u78 Z291 78),Z2522,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z967,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),Z967,Z967⟩,⟨(R Z1358 u94 94),(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z1931,Z6864,Z1931,Z1931⟩⟩,⟨⟨Z429,(R u113 Z2614 113),Z429,Z429⟩,⟨Z1039,Z3534,Z1039,Z1039⟩,⟨(R u12 Z1425 12),(R (R Z5496 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2122 109),Z7713,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2243,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u12 Z579 12),(R u127 (R u103 Z2830 103) 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1167,Z3760,Z1167,Z1167⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5660 u60 60) u96 96) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z158 12),(R u45 Z2383 45),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z883,Z3015,Z883,Z883⟩,⟨(R u93 Z1293 93),(R (R Z4457 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1763 u106 106),(R (R (R (R Z5844 u60 60) u106 106) u112 112) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩⟩,⟨⟨Z303,(R u113 Z2549 113),Z303,Z303⟩,⟨Z971,Z3339,Z971,Z971⟩,⟨Z1383,(R (R Z5337 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7204,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩⟩,⟨⟨Z459,(R Z2652 u60 60),Z459,Z459⟩,⟨(R u29 Z1057 29),Z3614,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5556 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,Z2159⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u12 Z2255 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u12 Z591 12) u16 16),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u88 Z1184 88),Z3764,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z920,(R u127 Z3042 127),Z920,Z920⟩,⟨Z1336,(R (R (R Z4663 u60 60) u106 106) u124 124),Z1336,Z1336⟩,⟨Z1818,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z1818,Z1818⟩⟩,⟨⟨(R u79 Z343 79),(R u113 Z2556 113),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z988,Z3399,Z988,Z988⟩,⟨(R Z1407 u95 95),(R (R Z5387 u60 60) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u103 Z2016 103),Z7548,(R u103 Z2016 103),(R u103 Z2016 103)⟩⟩,⟨⟨(R u78 Z502 78),Z2734,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1082 93),Z3618,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u29 Z1469 29),(R Z5593 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2214⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9558 ok9558)
