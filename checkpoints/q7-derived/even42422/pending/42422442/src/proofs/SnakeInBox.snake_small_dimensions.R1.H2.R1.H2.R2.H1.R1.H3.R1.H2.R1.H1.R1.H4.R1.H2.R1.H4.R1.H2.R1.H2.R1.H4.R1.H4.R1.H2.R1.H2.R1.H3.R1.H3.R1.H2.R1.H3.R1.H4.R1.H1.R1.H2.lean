import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s32653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 112162266251316) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 698139315498287116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974951) (lf 7231799293808627335180) (lf 974951) (lf 974951))) (node (node (lf 109960357789828) (lf 3162467) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015105872015) (lf 7527082315773431414812) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 1130533258775068692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 8560027921910960783380) (lf 7449960495) (lf 7449960495))) (node (node (lf 3556941829) (lf 900806791724818462) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1130533260654116912) (lf 14832803989) (lf 14832803989)) (node (lf 68727329169461) (lf 8707800041680603316260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546511) (lf 138551552344142) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 105561169969216) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 5460866824533992112136) (lf 6510338135) (lf 6510338135)) (lf 991297))) (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 138550679928886) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 1130531059214909452) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 7674674273965792755724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797112474035109892) (lf 3195253) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11216124835161333678124) (lf 954848890963263516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412365) (lf 1130531059885998102) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 9076734914359372414996) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838921751) (lf 107213927415852) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 819750797746552878) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164759) (lf 1130534360702631992) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 98966515908636) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 9298122893429356281928) (lf 16980123837) (lf 16980123837)) (node (lf 1843409) (lf 6051207670890045292552) (lf 1843409) (lf 1843409)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 138551887888456) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 1130494775464869902) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8559964868217642598414) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794827) (lf 3244417) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282405043) (lf 819742001653530654) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 1130531060825522212) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192107241) (lf 9076590800270807924758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393685) (lf 918841538447507508) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 9298023803242437673012) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 1044949473161969744) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8121147509) (lf 9076734940747651481668) (lf 8121147509) (lf 8121147509))) (node (node (lf 15369412773) (lf 112160789856286) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 137998641618964) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 8707691939896383438856) (lf 1925283) (lf 1925283)) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 123159664394326) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 1130538755930636302) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 8781478919489890746382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1080950780041494558) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1130533259983028262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 6789149506826970382372) (lf 1990771) (lf 1990771))) (node (node (lf 10478020865789331144716) (lf 107215269593152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 900819989085880374) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1108013062084804712) (lf 6510321741) (lf 6510321741)) (lf 8389566557)) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1130504670667014152) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 9076861008551869251592) (lf 16443580645) (lf 16443580645)) (lf 3359007)))) (node (node (node (node (lf 9518673074317735018500) (lf 3178801) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15637880969) (lf 131953475846196) (lf 15637880969) (lf 15637880969)) (node (lf 5839069191) (lf 738675560435449868) (lf 5839069191) (lf 5839069191)) (node (lf 16577798375) (lf 6789140486433576091660) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 7084369465202851627036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 1130537656821645332) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 7674674278363839266836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 783720904101576748) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170178103) (lf 7822338316140471222316) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510330671253) (lf 1130537658700693552) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 8707908128071660404772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966579343) (lf 1135023665269669972) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 963875881427320896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 8559919828922833928200) (lf 778327) (lf 778327)) (lf 8389599345))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 116561118134336) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1130534357749841932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 9076626823570268815372) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 3277175) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1080949680529866780) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 1130534358420930582) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 9076897043945958047764) (lf 7584210993) (lf 7584210993))) (node (node (lf 118208171532435) (lf 819750800632234030) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 8855337970971087274030) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255881) (lf 936856485035114564) (lf 15101255881) (lf 15101255881)) (node (lf 7986896983) (lf 8560172056890246201400) (lf 7986896983) (lf 7986896983))) (node (node (lf 1400995) (lf 112160655638556) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 1080976068271784012) (lf 12684992669) (lf 12684992669)) (node (lf 13060808272824844976162) (lf 8559964864919107715080) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 123158993305676) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 1130504671069667342) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 6789140487533087719438) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593097067773902854) (lf 11544059948) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 864777997927317534) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898653896) (lf 1107975678689460260) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 7674728322658879438870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 153935386165268) (lf 1135006073083625524) (lf 153935386165268) (lf 153935386165268)) (node (lf 8120639543) (lf 7822338320538517733428) (lf 8120639543) (lf 8120639543)) (node (lf 2056413) (lf 1071971070926241872) (lf 2056413) (lf 2056413)) (node (lf 8121147449) (lf 8707908152260916215888) (lf 8121147449) (lf 8121147449))) (node (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (lf 3326223))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 61026184060943) (lf 131956428636256) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 9076680867865308987406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 7527055302971760164908) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130537658029604902) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 6789194542823244169252) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 918844288233209928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11584834534455200006170) (lf 963870383869182006) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 1099008061853302892) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703804)) (node (node (lf 15637733541) (lf 138550008840236) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 1130517864806744072) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 7231763265011608305676) (lf 15906676933) (lf 15906676933)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 109963377180726) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1468229559387750406) (lf 1130500272888872972) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3244397) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 8855301932278463594524) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1130494776001740822) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796782) (lf 8560172037099036901396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954848892909928580) (lf 918828887084204067) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1080958476085739564) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667603) (lf 1130511270958104632) (lf 7986667603) (lf 7986667603)) (node (lf 139104664461493) (lf 9076734924254977064998) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15100797085) (lf 1135030262339436640) (lf 15100797085) (lf 15100797085)) (node (lf 4094074925) (lf 1080969471739166784) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271)) (lf 8121098305))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 12885884992) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1130538755796418572) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 9076734909961325903884) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 774706005379743774) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771788) (lf 747687708499165220) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695729) (lf 7231862349700968775702) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14363033800) (lf 1062957274601717828) (lf 14363033800) (lf 14363033800)) (node (lf 135805995245751) (lf 8781587028970692018232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348927599370608674) (lf 123155772080156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 1080981565829988430) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 9076473698983914684424) (lf 1876163) (lf 1876163)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 15033172046) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 1130517865209397262) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 8707601871202370748430) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911367) (lf 12080930868) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 900806794946347038) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 1130504672680280102) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 8707800033984021921814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 237595) (lf 1080971125167358006) (lf 237595) (lf 237595)) (node (lf 8120705081) (lf 1135006070466347060) (lf 8120705081) (lf 8120705081)) (node (lf 1826971) (lf 1107999867945271376) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 9003074071839315427408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282355879) (lf 95669054717996) (lf 12282355879) (lf 12282355879)) (node (lf 4362543153) (lf 698140414741495816) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 138554572243056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 8781695092272004923406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7822230229749414133804) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1130504673351368752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16309182643) (lf 9002803831672416895012) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 109964249989192) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 900825483825446976) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130538762238869612) (lf 15101305037) (lf 15101305037)) (lf 974959)) (node (node (lf 12416508041) (lf 117659421818926) (lf 12416508041) (lf 12416508041)) (node (lf 11953940565910847266820) (lf 1130533257969762312) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369543845) (lf 6051198665889813790732) (lf 15369543845) (lf 15369543845)) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1130511268005314572) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 7674638245168773726220) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888523) (lf 3285391) (lf 24740957888523) (lf 24740957888523)) (node (lf 62126769446957) (lf 7822320292945868685340) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 1130511268676403222) (lf 7449731087) (lf 7449731087)) (node (lf 131407344877742) (lf 8560226080294565445652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087519248516) (lf 107213927071788) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104703966975552176150) (lf 7084369475098456277038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650899) (lf 1130531062167699512) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513849524) (lf 7674674293757002055728) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 15033680028) (lf 138551552344184) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 7822338331533634011208) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 117661166649416) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 1130485979371716622) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 7674512145478718750734) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174817457) (lf 7379508364282998194206) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579145) (lf 936838887815544859) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 7674593214670058078230) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 95668451344430) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 7822284277342989189172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1098986071620747332) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 8560226106682844512324) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12148121765) (lf 94568603549726) (lf 12148121765) (lf 12148121765)) (node (lf 4228243487) (lf 1135023662652391508) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 7674638242969750470664) (lf 1892547) (lf 1892547)) (lf 3457291))) (node (node (node (lf 1543577607) (lf 3342673) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486540) (lf 123159530176596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 7674593210272011567118) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988618) (lf 13691543628) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 8855392005370522796062) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (node (lf 8892402629997261095088) (lf 9076861016248450646038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302683) (lf 918841539252813888) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 864791192066850870) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 1071984265065775208) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 9076897090125446414440) (lf 2056435) (lf 2056435))) (node (node (lf 15503646887) (lf 109962706092076) (lf 15503646887) (lf 15503646887)) (node (lf 12953559225) (lf 1130494775062216712) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 7527046286976412385308) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 1130517865612050452) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 1946329107) (lf 107212853674012) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759956) (lf 7527091331768779194412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 1130517867491098672) (lf 14295916693) (lf 14295916693)) (node (lf 64329148440629) (lf 8707691955289546227748) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10551816850382935736334) (lf 112163273244748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 7822338327135587500096) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1130538762373087342) (lf 16980353237) (lf 16980353237)) (lf 1024097)) (node (node (lf 11879620745) (lf 138550143057966) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 1130537656016338952) (lf 117111747289221) (lf 117111747289221)) (node (lf 860263) (lf 7674512144379207122956) (lf 860263) (lf 860263)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 12080234548) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 8559964867118130970636) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 7822230220953321111580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1071941933398343700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076637231) (lf 9002749779680795328532) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704687637) (lf 89620801847326) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 7896107278036934131756) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 1071953478740197424) (lf 16443416773) (lf 16443416773)) (node (lf 112434676557187077582389332) (lf 8781587017975575740452) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12819095703) (lf 1008922875703066708) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 8855392024062220468288) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 5534653800828964536328) (lf 794719) (lf 794719)) (lf 925793))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 109964048269376) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1062934733606715404) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 8560117989505461846028) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 3309941) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667154990) (lf 9298113862040845713436) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62127843434573) (lf 1062934734277804054) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 9003056024455457079316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832446984211) (lf 1135001675037114412) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 9297978763947629002798) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951382) (lf 1130537659237564472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 9076734929752535203888) (lf 8121147479) (lf 8121147479))) (node (node (lf 319523) (lf 100066027552796) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 1080973869785677896) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 13690847308) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 792718756098211854) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 9076473702282449567758) (lf 1941613) (lf 1941613))) (node (node (lf 43433863536651) (lf 10940022812) (lf 43433863536651) (lf 43433863536651)) (node (lf 12148170899) (lf 9297978755151535980574) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 1062939682415673380) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107217) (lf 7674674279463350894614) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825393673) (lf 954862087988478004) (lf 3825393673) (lf 3825393673)) (node (lf 66524279136309) (lf 7527172400960118521908) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827037) (lf 1130531063778312272) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 9003056050843736145988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15369281669) (lf 10603839518) (lf 15369281669) (lf 15369281669)) (node (lf 12953575583) (lf 138005084799003) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 9076626821371245559816) (lf 1990851) (lf 1990851)) (lf 3162383))) (node (node (node (lf 122887) (lf 3490133) (lf 122887) (lf 122887)) (node (lf 34637904994343) (lf 131955757547606) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 1130485979774369812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 9076626824669780443150) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 9298239963929923944478) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 1071947981182058534) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 7231871364596804927524) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164980977407000588) (lf 1135012670153392192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 954863184614424630) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130538761970434152) (lf 6510321693) (lf 6510321693)) (lf 14020088509751603462204)) (node (node (lf 11879637157) (lf 123156845821996) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 5460875833932270125068) (lf 15638241477) (lf 15638241477)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 12080578612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1468229559387799624) (lf 747682759690207244) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 15638257831) (lf 7231862344203410636812) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3260777) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 7896026204447548293148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449747535) (lf 1130538756333289492) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 9002839851673342902292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 8265060173910305767468) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1107982275759226928) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 9076861023945032040484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122606218043535) (lf 117658683899990) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 9298122889031309770816) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 9076428662987640897544) (lf 6376054815) (lf 6376054815)) (lf 8389599329))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 117660629778496) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399365) (lf 1098963530625744908) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 7674728317161321299980) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093893) (lf 3342711) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 1134992876326813724) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 1130537656955863062) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 6125057705276382412822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 878307492130979886) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 9298059828740921819182) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239497) (lf 1130517868833275972) (lf 15101239497) (lf 15101239497)) (node (lf 65428660084791) (lf 9076680890955053170744) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1466531) (lf 10469621788) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 8855392030659290234956) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 8707538817509052563464) (lf 1892581) (lf 1892581)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3440973) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 7231862345302922264590) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593105863866925062) (lf 13087637548) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308920467) (lf 9298023791147809767454) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 792724804284579878) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 8560172038198548529174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 153935386165256) (lf 878307492667850806) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543157) (lf 954862085102796852) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1130534362313244752) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 8781695128555888640080) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10846928735012479320070) (lf 131951999451166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144030826654) (lf 1130481580922486792) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (lf 3522835))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 15033368672) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 792718756500865044) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 8560226076996030562318) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 1335416) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 783720898397323308) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 1107976778201088038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 7231916400593078714404) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312397) (lf 109962102161480) (lf 10537312397) (lf 10537312397)) (node (lf 1564861) (lf 9298122883533751631926) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130537662727225452) (lf 8389369933) (lf 8389369933)) (lf 1139548161054572732)) (node (node (lf 12416589991) (lf 105564793733166) (lf 12416589991) (lf 12416589991)) (node (lf 11953940565911115726917) (lf 1044920334828765192) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676901) (lf 8559928838321111941132) (lf 15906676901) (lf 15906676901)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 112162400469046) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1468229559387799558) (lf 828747552983023628) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1108016365787996326) (lf 6789149493632830849036) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 864776898415689756) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214671) (lf 792718756635082774) (lf 5302214671) (lf 5302214671)) (node (lf 1080995317913796782) (lf 8781532965983954173972) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248530) (lf 918828892922937388) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 8855392013067104190508) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151127) (lf 936849887965347896) (lf 5839151127) (lf 5839151127)) (node (lf 139104664330421) (lf 9076843010646034153510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15101075615) (lf 131954482544752) (lf 15101075615) (lf 15101075615)) (node (lf 4094074909) (lf 9298239982621621616704) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9076437670186895654920) (lf 15101321431) (lf 15101321431)) (lf 8120967233))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 698139315632504846) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 9076842996352382992396) (lf 7315742795) (lf 7315742795))) (node (node (lf 918820095354028164) (lf 3219847) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460909) (lf 7379481342685233922078) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771784) (lf 792723704772952100) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194641) (lf 7674584207470803320854) (lf 7584194641) (lf 7584194641))) (node (node (lf 819742003734659206) (lf 95668451000366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 7896026217641687826484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034138824) (lf 1130533261996294212) (lf 15034138824) (lf 15034138824)) (node (lf 135805189939383) (lf 9076734934150581715000) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10773348923200854310916) (lf 131951865233436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 131949449314382) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131)) (lf 3293449))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 16107044942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1044920335231418382) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873069) (lf 8781388847497343172622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 12215148598) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 9298059819944828796958) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 882796796832153638) (lf 7718232147) (lf 7718232147)) (node (lf 132506789224625) (lf 9076734915458884042774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 253979) (lf 100066497855542) (lf 253979) (lf 253979)) (node (lf 11511308769138242404404) (lf 7527136373262611120182) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (node (lf 8121032761) (lf 9076861048134287851600) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745419399) (lf 98967589650476) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 1130485978969063432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117)) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 16912449656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 882790749048438804) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 9076842997451894620174) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 8855247897879028072492) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 882802294390292528) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 7231952429390097743908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 1135017070347386952) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 8855337980866691924032) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1099009161364930670) (lf 16980386013) (lf 16980386013)) (lf 1720439936224313406)) (node (node (lf 15637880999) (lf 123156980039726) (lf 15637880999) (lf 15637880999)) (node (lf 11953940565911115702276) (lf 1071941932593037320) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 6124985642184786214924) (lf 1892455) (lf 1892455)) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 123157516910646) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 936833944040112140) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757368004680) (lf 8560081960708442816524) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143932939) (lf 3342703) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 7822338307344378200092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644900102929465358) (lf 936833944711200790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 8707800032884510294036) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7379517380278345973806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134423) (lf 1062950677531951160) (lf 14430134423) (lf 14430134423)) (node (lf 1103514964915290292) (lf 8560118009296671146032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 123158188507292) (lf 86871887822876) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559221) (lf 1135017065582280776) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 8559955857719852957704) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 738668406630473742) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 6051207674188580175886) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080969475564880044) (lf 810734802398773278) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353741) (lf 936838892849070116) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161841) (lf 9076545764274534137878) (lf 7584161841) (lf 7584161841))) (node (node (lf 963870386419851398) (lf 1135002774548742190) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 7896071253637961613364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1130537660042870852) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 8707800059272789360708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11611185285) (lf 100066161770526) (lf 11611185285) (lf 11611185285)) (node (lf 516143) (lf 1135030259722158176) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 131955623329876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1130534357884059662) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 7674638246268285353998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95668115988614) (lf 13691805772) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 954849990474891294) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919390896) (lf 9076870023447705403414) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 9298023804341949300790) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 9076870070726705397868) (lf 2056427) (lf 2056427))) (node (node (lf 15503515783) (lf 112161729380396) (lf 15503515783) (lf 15503515783)) (node (lf 12953559217) (lf 792718755695558664) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 9003056017858387312648) (lf 7852564517) (lf 7852564517)) (lf 3473693))) (node (node (node (lf 1188989884648439812) (lf 3375457) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403519221903) (lf 783712105122873372) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1044920335634071572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 6493992585651732906004) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190509587) (lf 774708756708950046) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 864785694508711980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1044931880975925296) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 7674728330355460833316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960965571011592206) (lf 1135019269370642508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 7896125303430559924288) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1108019659154571380) (lf 16980353229) (lf 16980353229)) (lf 1024065)) (node (node (lf 15637815461) (lf 100067638165556) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 1107970729612066824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 8559955859918876213260) (lf 7047274535) (lf 7047274535)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 15637881009) (lf 116560312827956) (lf 15637881009) (lf 15637881009)) (node (lf 5839118409) (lf 698140415009931276) (lf 5839118409) (lf 5839118409)) (node (lf 843815) (lf 9076473701182937939980) (lf 843815) (lf 843815))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 810733702887145500) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 1130534358286712852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7674593213570546450452) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 1134996726899245086) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 8855337969871575646252) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295802005) (lf 1130534360165761072) (lf 14295802005) (lf 14295802005)) (node (lf 112434676557187077582389300) (lf 9002947946860493013028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14966579351) (lf 116559172272212) (lf 14966579351) (lf 14966579351)) (node (lf 2056363) (lf 954868682172563520) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 6051162634893771505672) (lf 6510338079) (lf 6510338079)) (lf 925761))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 112163071557696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1130533258238197772) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8707691942095406694412) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049483) (lf 3342709) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667154988) (lf 8855401011470265925660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434569) (lf 1130533258909286422) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 9076843000750429503508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8855301942174068244526) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 1107986673805738040) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 9076861030542101807152) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351843) (lf 105563585773596) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 9298239987019668127816) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 6789077433839769534472) (lf 876645) (lf 876645)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 1130500273023090702) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478797) (lf 6125057700878335901710) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 13087506460) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 1071946881670430756) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107185) (lf 8560117995003019984918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825377289) (lf 1008905283517022260) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 7822320306140008218676) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1062963871671484496) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 9076843027138708570180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229502117) (lf 116558836432926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 698134917183275016) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3539285) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 14362280022) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 738675560972320788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 7674728318260832927758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570207763) (lf 16107044899) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025331) (lf 1134993975838441502) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 13651122103080490516530) (lf 7674593222366639472676) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10478164998020038606868) (lf 1135014321366990912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 9298113876334496874550) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (lf 139104664527037)) (node (node (lf 12416508069) (lf 131952938975276) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 138550545711156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1468220762757857286) (lf 1130494775330652172) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 16577847527) (lf 7674584201973245181964) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 819740902141902876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465167) (lf 738675561106538518) (lf 5436465167) (lf 5436465167)) (node (lf 132507192058031) (lf 9076626827968315326484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 810742501865848876) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 918828890037256236) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130538758212337712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 7674638259462424887334) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191210140077751713934) (lf 1135024764781297750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 1008911877701107776) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 5534662808028219293704) (lf 778319) (lf 778319)) (lf 8389599297))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 123158187999296) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 1130537656284774412) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 8560226075896518934540) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 6420241643651337650206) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502292552) (lf 1107970730551590934) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7584194665) (lf 6493992586751244533782) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488007) (lf 900827139535339566) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 8855392014166615818286) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159665344712) (lf 1044942876092203076) (lf 123159665344712) (lf 123159665344712)) (node (lf 7986667575) (lf 8560226100085774745656) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 1080980466318344270) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 8781325793804024987656) (lf 1925349) (lf 1925349)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 13691191372) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 1130511268139532302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 7674584203072756809742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593105864873598982) (lf 11678277678) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929043885775664726162) (lf 7822320294045380313118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 9076680872263355498518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 153935386148872) (lf 900827140072210486) (lf 153935386148872) (lf 153935386148872)) (node (lf 66524816023605) (lf 9298122882434240004148) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827019) (lf 1098992668690514000) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 9003056057440805912656) (lf 8121131113) (lf 8121131113))) (node (node (lf 10847144907794593103878) (lf 10604183582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 698139315229851656) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9076680864566774104072) (lf 7852597349) (lf 7852597349)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 138553498501216) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 1130500273425743892) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 8781587005880947834894) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 1597560) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 1130538757541249062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 7674638258362913259556) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861589) (lf 109964249645128) (lf 12684861589) (lf 12684861589)) (node (lf 1548467) (lf 1080963974181027894) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1108015258624950299) (lf 6241755165) (lf 6241755165)) (lf 1139548160517701820)) (node (node (lf 11879637129) (lf 109962840309806) (lf 11879637129) (lf 11879637129)) (node (lf 11953868503918762827780) (lf 1130531058946473992) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547845) (lf 9076437672385918910476) (lf 16443547845) (lf 16443547845)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 1044936280432214152) (lf 12214452278) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 1130504670935449612) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 9298023790048298139676) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449862223) (lf 1130500273559961622) (lf 7449862223) (lf 7449862223)) (node (lf 131957436268718) (lf 9002893894868871446548) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 954862087049461892) (lf 918841537910636588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633159703) (lf 9298239971626505338924) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 1130517868027969592) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513980628) (lf 9076861025044543668262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15101075613) (lf 1135039058432458864) (lf 15101075613) (lf 15101075613)) (node (lf 8389107765) (lf 1135012667536113728) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 6789068426640514777096) (lf 15101321375) (lf 15101321375)) (lf 14167657960940944228416))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 112163608428616) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 1130484879860072462) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 9076861010750892507148) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 783713201815928862) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078755400) (lf 828752501791981604) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194609) (lf 8560027923010472411158) (lf 7584194609) (lf 7584194609))) (node (node (lf 963857191810515078) (lf 107214061289518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 819754096281436212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034122440) (lf 1071964473856475204) (lf 15034122440) (lf 15034122440)) (node (lf 135805928259798) (lf 9076843020541638803512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10773348927598900822020) (lf 10469965852) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 8855401042256591503444) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 6789194527430081380360) (lf 1925351) (lf 1925351)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 983118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 1130531059349127182) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 9002749776382260445198) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86871016292486) (lf 12886237248) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 8855355976573503766558) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 9003056025554968707094) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 221203) (lf 107214598504502) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1062977065811017832) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 9076897076931306881104) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503581351) (lf 100067101294636) (lf 15503581351) (lf 15503581351)) (node (lf 12953575609) (lf 738675560167014408) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 8855148809891132719132) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1130511268542185492) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 9076861011850404134926) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 810737553593761820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 810742498980167724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 1130511270421233712) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 7674674287159932289060) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 112161125417036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 900825486644019264) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130537662861443182) (lf 15101304989) (lf 15101304989)) (lf 1024121)) (node (node (lf 15637733513) (lf 131953073193006) (lf 15637733513) (lf 15637733513)) (node (lf 117111747322053) (lf 1130534357481406472) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 6789068428839538032652) (lf 7449944167) (lf 7449944167)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 131953610063926) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1130517865075179532) (lf 7047094345) (lf 7047094345)) (node (lf 13282196226605860044872) (lf 9002803818478277361676) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678124) (lf 1080949679992717340) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8781587009179482718228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 7896026214343152943150) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 1130533261190987832) (lf 14967038103) (lf 14967038103)) (node (lf 9298262528114529304756) (lf 8707691961886615994416) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033958558) (lf 94568469331996) (lf 15033958558) (lf 15033958558)) (node (lf 12953559213) (lf 8855392028460266979400) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 8707529810309797806088) (lf 1843423) (lf 1843423)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 131954818023496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 738675560569667598) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 6789077437138304417806) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1130517866685792292) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 6789194535126662774806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 1135014320159031342) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 8855301945472603127860) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1107993270875504708) (lf 778323) (lf 778323)) (node (lf 135805122822326) (lf 8781587035567761784900) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 15369347237) (lf 105563719991326) (lf 15369347237) (lf 15369347237)) (node (lf 516127) (lf 1135039055815180400) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 7674674271766769500168) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 14228062292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 1098963530759962638) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 9076590795872761413646) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 1335374) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 8855401012569777553438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 9076897045045469675542) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269899) (lf 1080971125838446656) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 7896107283534492270646) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956932425629850) (lf 1099005862830047336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 9076897092324469669996) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 11543363628) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 1130500272620437512) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 9076842994153359736840) (lf 6778560549) (lf 6778560549)) (lf 3490077))) (node (node (node (lf 13490004103) (lf 3408225) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 7084360458003596869660) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1130531059751780372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 6789140490831622602772) (lf 7584210991) (lf 7584210991))) (node (node (lf 3557007381) (lf 878296495940796446) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 9298023798844391161900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804037) (lf 1130531061630828592) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867061) (lf 8560172045895129923620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399830) (lf 131954482479182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 8855355995265201438784) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1130538762775740532) (lf 14832738461) (lf 14832738461)) (lf 991345)) (node (node (lf 12416491657) (lf 105565196386356) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 1130538755527983112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909415) (lf 6051207673089068548108) (lf 909415) (lf 909415)) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 123157382692916) (lf 15637815433) (lf 15637815433)) (node (lf 6912925769) (lf 1130485979237498892) (lf 6912925769) (lf 6912925769)) (node (lf 16040927463) (lf 6125057699778824273932) (lf 16040927463) (lf 16040927463))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7010555477762724118670) (lf 9297969746852769595420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465227) (lf 1098963531162615828) (lf 5436465227) (lf 5436465227)) (node (lf 7449731119) (lf 7674638249566820237332) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516339626131) (lf 783720896249823267) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 9298059827641410191404) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443416725) (lf 1098975076504469552) (lf 16443416725) (lf 16443416725)) (node (lf 112434528969722038816768052) (lf 9076734923155465437220) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12819095695) (lf 116561319755860) (lf 12819095695) (lf 12819095695)) (node (lf 2056347) (lf 9298113881832055013440) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 7674476113383164837896) (lf 6376054863) (lf 6376054863)) (lf 794689))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 12885540928) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1071941932861472780) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 9002839847275296391180) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479093899) (lf 3252619) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 963856090218020892) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 1071941933532561430) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211025) (lf 9076861015148939018260) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615985488019) (lf 810743601377476654) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 9298023799943902789678) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150857) (lf 1130538758749208632) (lf 14430150857) (lf 14430150857)) (node (lf 66528440148023) (lf 7674728341350577111096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 109961632350236) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 1135017065582624840) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 7674521149379438624776) (lf 827427) (lf 827427)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 117661435084876) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328513094859710474) (lf 828747553117241358) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68727060930637) (lf 6493992582353198022670) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448981879698046982) (lf 10940039198) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 8855301933377975222302) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 1098968479434702884) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 9076626829067826954262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 153933104447496) (lf 98966986227764) (lf 153933104447496) (lf 153933104447496)) (node (lf 66524816023607) (lf 9298059832039456702516) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 1130533262801600592) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 9076861041537218084932) (lf 8121147497) (lf 8121147497))) (node (node (lf 8412526040113556504708) (lf 117658348077086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 1130480481410842632) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293455))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 61026184060967) (lf 138552827412566) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 747682760227078164) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 8781532962685419290638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 16107462768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 6715398563727063498796) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995510293) (lf 1098969578946330662) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606860) (lf 918844280247222307) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 8855401025763917086774) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 11208532105) (lf 11543707692) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 936833943771676680) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6789041407241773760524) (lf 16443613413) (lf 16443613413)) (lf 3473695)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 105565330604086) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468229558850879494) (lf 792718755963994124) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 7822284264148849655836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806735) (lf 747682760361295894) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268774) (lf 7674728321559367811092) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 810733704834072708) (lf 900814494413422636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508503) (lf 9298077842039919706156) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 882806692436803640) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 8781587019075087368230) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12953313437) (lf 123156242038880) (lf 12953313437) (lf 12953313437)) (node (lf 4362575901) (lf 9298167925027583557696) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 7231763262812585050120) (lf 6375989279) (lf 6375989279)) (lf 8121098337))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 131954281152576) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 1107970729880502284) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 9002947933666353479692) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 7527046288075924013086) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540220488) (lf 1130538756467507222) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695761) (lf 6789140491931134230550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 954858786567913518) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034138836) (lf 1130531062973005892) (lf 15034138836) (lf 15034138836)) (node (lf 113038991888536552793096246) (lf 8707800052675719594040) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10773132750418740527108) (lf 117658213859356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 116556286296142) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 9002686722688942260232) (lf 1990885) (lf 1990885)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3408207) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 138552156323916) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 936833944174329870) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 8560027918612425900046) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911371) (lf 13087653934) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 8855337962174994251806) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 828753601303609382) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856689) (lf 8560226081394077073430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9298239976024551850036) (lf 8120639541) (lf 8120639541)) (node (lf 2056415) (lf 1130537660848177232) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 9076843033735778336848) (lf 8121131065) (lf 8121131065))) (node (node (lf 10847144912192639614982) (lf 138549069316126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592313) (lf 1130484879457419272) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 16107110512) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 828747553519894548) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 9076734911060837531662) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 828759098861748272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861581) (lf 963880284506996808) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 1135007169977974838) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1108015261108060268) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700)) (node (node (lf 15637815463) (lf 11677581358) (lf 15637815463) (lf 15637815463)) (node (lf 11953940561512800755716) (lf 1062934733338279944) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547813) (lf 5534689831825006821388) (lf 16443547813) (lf 16443547813)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 882790748511567884) (lf 5436416069) (lf 5436416069)) (node (lf 13282196226605860044900) (lf 6789194529629104635916) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 7527172387765978988572) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989263) (lf 1130504671606538262) (lf 6375989263) (lf 6375989263)) (node (lf 131957436235950) (lf 9076680871163843870740) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957683957892) (lf 94568939372588) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 810743598491795502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1044936279022436408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 7231952435987167510576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12886196380) (lf 138549404860536) (lf 12886196380) (lf 12886196380)) (node (lf 4094009373) (lf 918844280381472840) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 13422411848) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638077641) (lf 698140415144149006) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 6051198666989325418510) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707914) (lf 3506557) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607917) (lf 7084360459103108497438) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085556937) (lf 882795697320525860) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 9076536757075279380502) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386419851410) (lf 1080971124630487086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 7527136372163099492404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 1130534361507938372) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 9076861034940148318264) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88255274414894044026257412) (lf 138548935098396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 1080980466855444564) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 7231916385199915925512) (lf 1990887) (lf 1990887)) (lf 3440907))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 16912449614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 1062934733740933134) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 9076536752677232869390) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 13087801408) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 1080950779504345118) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 936839992360697894) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919587504) (lf 9076843001849941131286) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286299) (lf 1135007172595253302) (lf 1286299) (lf 1286299)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 9076861061328427384936) (lf 2072827) (lf 2072827))) (node (node (lf 12282290311) (lf 105564659515436) (lf 12282290311) (lf 12282290311)) (node (lf 12953575601) (lf 747682759421771784) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 9076734907762302648328) (lf 7315693605) (lf 7315693605)) (lf 3391773))) (node (node (node (lf 747680011046158471) (lf 3539291) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 936833944576983060) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 9076473705580984451092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 954852741669879836) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 936845489918836784) (lf 16443416787) (lf 16443416787)) (node (lf 68727329415221) (lf 8560118002699601379364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 1080976073842098252) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 9298059838636526469184) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1108016360619688046) (lf 14832804045) (lf 14832804045)) (lf 1024113)) (node (node (lf 12416589989) (lf 11677925422) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 1098963530357309448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 7231790286609372577804) (lf 7986815079) (lf 7986815079)) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 12214796342) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 1044920335097200652) (lf 5436416009) (lf 5436416009)) (node (lf 13282196226605860028488) (lf 7231952416195958210572) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9887652997285959254020) (lf 3424627) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155862660497452) (lf 8855392004271011168284) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 44535523156041) (lf 1044920335768289302) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 9002947938064399990804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838725143) (lf 94568939716652) (lf 5838725143) (lf 5838725143)) (node (lf 101717107957911) (lf 8855256906177794457646) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 1071957876786708536) (lf 16577650839) (lf 16577650839)) (node (lf 1135041811574325428) (lf 7674728336952530599984) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15033958556) (lf 95667980976156) (lf 15033958556) (lf 15033958556)) (node (lf 12953559197) (lf 9298113886230101524552) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 9076464691784659927048) (lf 1843421) (lf 1843421)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 13422755912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249731208) (lf 747682759824424974) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 7674521152677973508110) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898653896) (lf 1044925283906158628) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7583965233) (lf 7674638250666331865110) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675913) (lf 819754099167117364) (lf 1543675913) (lf 1543675913)) (node (lf 35737953558581) (lf 864790092555223092) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 1130538759554515012) (lf 679963) (lf 679963)) (node (lf 1112522164304265398) (lf 9002947964452679057476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12148056197) (lf 109961766567966) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 137997836312584) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1107970730014720014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 7674674275065304383502) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 1597518) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 963857189729648670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1062940781927301158) (lf 16309182611) (lf 16309182611)) (node (lf 1085497268139327664) (lf 6494001601647080685604) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1286173) (lf 105564055994432) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8855337975369133785142) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (lf 8389566573)) (node (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 828747552714588168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 9003074032256896827400) (lf 15906709733) (lf 15906709733)) (lf 3522845))) (node (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971407) (lf 7379508363183486566428) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 1062934734143586324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 7674584206371291693076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704491029) (lf 810737553727979550) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424645268) (lf 900814488709169196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 1062946279485440048) (lf 16443482325) (lf 16443482325)) (node (lf 66528305913909) (lf 8560226089090658467876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399822) (lf 13087211598) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 1080969471202017344) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 5239505895649074839560) (lf 16980353181) (lf 16980353181)) (lf 991329)) (node (node (lf 15637880997) (lf 109963242962996) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 698136016963354636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 6789077436038792790028) (lf 7449927719) (lf 7449927719)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p32653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2114208850f0e79433e30281a300ba147c8678329026e04e406f80e91cfe00b403d90170f5e1ecc45988790f361ff400481cd018643460c08e4ca19f18140d1805d1dea433c18081cf0fea22c43d6807b028a00a4018907f1cfe3bec0b585051fe5433e77a851f028a04e40748e7ea19b07cc77250c3840a3bb2364c6090c0a068c3d787b50f66430c459882b10f21b2444188450ffa3c0c86486310dc216a2865c265039943260d18605039e1044180850f0e75431e12f80dca18718140d187af0f6a1ecc459882b10f2220c42287fd08220734287825f21861cea862c843213e0732861c5bd0dc21a4c2d486311e0543060b580471fe542fe77281a30bf242f41018eed04ca1ac484081cca17b17e47728eb31dea0c2c17f86ad210342043ff50bb8016006c2f68503080142e60b590b78016005c2828110a16b1d3478250b38652147c39c50b18c1a1d34857cfb71e0942b60908410a15705ac0cf50a99f2620fa853c427006241ac4438143028a22cc7598e7f106a05ac1f884e31fe542960a18eb2a147002c00b90a18a0e0bc408a509f90f21ff284ec7471e0d426e2e5861aa133183439f90978b7a1a6284ac51d0a361572849c8791119424630d840f211f401c442508d84ce0732845c181026d4226167871aa10f1b9c2f685c6a10b17b4281900e91030f844405083862a0bfa840c82b111e185a83fc02f0056383283ec6010a2a10427e6c5f70ea61cb43bb877b0c3a3f341a9433990f21eca19bc33706ea0ce283dc03f20a541e602f808500113fde0d08ff6a0ef1c54162867685ff068c17f507583460c340e7901d0c3941ce0d18265039a031c838c7f920df229c3e2506d801e002c0994aa1801604d217fc5fb00ca073a17dc2ff06da0bea09dc42d0bc618b209bc13b002e04da38fc0e9021d1c6638086fd154119de38f85af0e3119ce33b85ad0ce5200e44e8802a0d717e430d50698be2071a833c32f0652083227dc4fb0ab9419631a8690a0c7022405850618dce1c5a82fc3c5066141762e28026a0b703a409a50599056223a0d9c1a1006a08ec0d9505781d2045282ac6df0c6a19d2829c089016941460748089004d413e373871a8e731ce42db873ca09b069c825c61103c12076457881ca093095412e821d0165411e04480b2a08b05740ab80b2a087135c37950419166228281fc08901a940f60d4821d004d405e02e9016a0770c340e7503984be1a4a81bc605081d40d604180d6a06701a4208503185820e22817c3710706094a816c04f022140ae0d3860f0b8d40a634a87aca027107c809502784ca27ba812d025141a1bec50250258dfa1bfc52f47ed80f61fb4811c8b30f5d4086453880ca03f18640e6901d8d2a221280dc8b11011404e806901300f540668038852a02f103c80ac07b107a404e45887ac9fbb005c7ee501184360a1a42fc8af10bd403e1f08433008a1002806c1a30fea20f40e78727082122b6218862c8f4b1e94456500b806a00f46fb50098fd6401e458883ca00b152c2ad847ca00706840d9500180da02027ffc2870d253ff6303862c9ff31d647fc4ffb8b9e108c1f74ff98dd215727fbc2d50ba200e40da4ff58e261daa7f9c0e9022102de05b800d01753fc60a983b5023a05f229dc153077203140bf44658e1e1c242e3446188c214ec2324f918a2e3e443f2476d8af61db27f7c7570ed61db437385e70b8d044e089800f02313fb602783fc8f3b00243ce879a9fd718ec22647d1915e1f427f4c5e307f53f9e35285f50c393f962e881b29fc71b2c06d4fe18bea1a8430e4fdf830204d47eec01d01a93f6e0ce8575032d3ece0008fb29fb30b241c44fd785820cca7eac18101a6007409a4fd3874e0eac0e34fd1916222127e7c0e902713f364458fcb91322082451c3e1034a01440134895916222523d0c7a111453f2662d8c590ab93f1e7dd88869f8b17c402883fe9f8721e441c4fc183023efe099801d01a53ef60c782ba9f7722cc3f64fb9830203627dbc6e70e753ed6167835c81d703ac1c44fab81d2013417981148fe706047d547a38f461fca04ac15d01293ece2e7861b1f633e1c1f84faf9f0a310a7d6c1bb004d1f9e00e813c8fc30f041ef410d821a1f823d3c7a70fcd3eae06a801d02653ea631a868e9f4f069c0f04fa581de04ca7d1c0e90265043645e887a8213043408480269f4315c425b847c9f3f20dc3dfc8a70f7d224645388909f3b1b9c38a4f9b914e23027ccc5731f2f0e9c7cac7570ed93e4e459883490cf22f443348518fae21f23d3c7a710a121ae43f886a9f231e94434481f90d621fc40f4f8f855a0f7a7c6c83910f21fc27c5c39d1ef13e2640b88af0fb13e1e41a88b3110d3e160ac815d01a93e0e10d82889f0318243164f7f8b6e16f434748b78b5616b434747a98f5222da7bec60d0e6d3dee0d481ab07113de610d82589eef112c2ae4f7586de0a227b9c07101a920be41787d7916a1f5a7b8c1b90746094a40ac8b510293dbe1f183e50ab93db626685169ed7086c1d183889ed305442b781649ecf28dc06289be8f571eac43385169ecb0afc18b48818bda100234bc7eb0d2b22c43fa40db8d2a16d434b40d981b2005406d47998f3222042d44805913a20127b1c8bd0fc11fa643f87e8917722f445d47dd874609523d4c7a90fb93d864f3809d14993d7e32083830ab9) (ReplayFast.packedGroup 6 0x68c86551259b663acc86a911f1dca015403d86050f6a1ecc4158879108a1ff4891c411024240d2890c6e70e6940ee2f185e120763bea88fc1f3105320a421e806f1dca3bd40368eb3061601ac72682071dda284451f8265069e27b44ff82c120bd20a66d98ef500aa002c13a80751dca051473f86050346435403d88290f5e1ecc78388b310f2147c41a87fd21c240d47f9852f0602064409b511d8bbe18d43608670a1c3174c870511b8bfa12642075119874e0bd288bc30b2069445621e8080a227020402081411cfd44462838534a21f01040405105873a094a115c22b1b663bfc1049104a21b08dc780510b87c21002882c43d1dea28fc040834906a20d3c02091051421434e81a88490602434c7835109881e441e065906f108144164ff8a2305820e6c17a5103839a0a8c80dd01b0fe944061b78286a1ff00fc04047e78fce034a87ec30b039d43ee23b8402a1b70f8402590da8ba7141428385d31df543e61ad8196a1ef147c194813685d70bc4283871a85c70bac17183889093068c424464d8c62193287ac16b016543ce3a08f04a1e3167c2808534a1db060406a50eb8b7216ec01350e7862a41f481a909fa13e210a86dc47707fd11d623a84690ab9434e28f8138a14b097c06b503b89d23c12184c59d0a6509d68528ef484573bfc184822a848309d4120808f044920a602d830d21d2073a2e9c5d91e09169e37583888613169c2d1805d0612182c30386091dca3c0c78390d500f61ecc43c87fd206a0734186826721863bd2184c8291e0e01742e990d500f61ecc43c87fd06123b9486990351dda0c341028ef4861307bc776805d21aa01ec0f98ef5034e1ecc43c880f0ba640ec0f0825f21ae0c2281dc1ef1dda3c1c02e90d500f61ed4415884520fa3acc0f98ef50b46104428787b310f2203c80b85d303a240ec0f98ef520ca3c0c24c8e4d028a39fc86cc18120b5434e2d385a30f6621e43fe81cd04be099c78186c120c920a602e85d30b92169c2d190d5202e01ec3da87b3105621e442287fd101e104428790d31dca073486486e71e0a176477d88291159434e86985c903de3bb486d8f050bb23bec456903b8d82435c3438f028ba73c042ea8efb0ba63c142d1805d21aa10c4281807b0f6a20ac42284110a1e14c2806c8b3110616a241cc13f1d651e863d0883896c3142c178871a9143022406b48758346016c424c60320751cae31a86708d9300c41f8422b8d923bfc115872b1dc920a636086cf21b23c0a395d0d50c0a068c02e807b202e1ebc3da87b3116620ac43c8883108a1ff42089035039a097c4148f070e5616a431786831e061b043038692905318140d181cd04be43c2288c50f067f0c0409c430987a20a8c3548fa91e050c163608fa884573bfc8698eff0c16069c364900d00ba177c3218cb921aa01ec3d787b50f6622cc4158879106a2284422880f16c20c040f081ef04be3bb486b88ad1df60fc41f7844f0aca0cfc7838601060a0c2480b84110886161c288854110ea21b443f88bd10522124231822b046b0f4414d422b846a08ac1b4433f84be0c0486f8f05067e1cda871c2270ce10cfe2de86e10ce219b4113875d05360cfc38250d78d36435a5b0c05d21aa01ec3da882b108a1ebc4598835201a438c86a860b21ce2d842188efb07e2437c78284e91cfe050c8758eb2a1bf1b9c39b50cd87c24332806d0df1dea07cc77290d50c0a068c02e90ed039a097c03d90170f5e1ed43d688b3105622c44418845201a3c1c878c609219216f437085a90d063c0c877c6c10d2543b602e90e98fea22c43d690d500f5437e02e90d500f61ed43d987ad105621e445888450ffa43a47728605201a3c1c30490df219143a687490e7028605147598e7f21d7147c7e750e7865e429286dc6e702861cec1978eb2a1b3099c77650d383e63bd2868c7d70fc5408e8118834a19f068c3018315039d1cf637086e31e0a178438d46c99e023bfc02e90d500f61ed43d9882b10f221143fe86c9060240d4772873d1dea0c9c1928f0720fa3aca39eceff0e7a4292866c04f21a51cf602e90d500f61ecc43c87fd0d920c0481a8ee50e7a203c86d90e8a06b068c30281ce8d931cf402e90d500f61ecc43c880f0ffa1ed441588450f5e22cc3cd90cd1d6641f478390d91dca068c30286c9039e10440e68eed0246097c1328009206a3932866d0e71dea434486790cca1a31ecc43c880f0ffa436c28f8ee5026e068c30286c9039a3bb413290d0a1cf439c874c7491e0d439e304851f21cb1cec86fc6e70e9e3c1239ec05d21aa01ec3da882b108a1cf477290df21c73c1c300907d08223acc28781f31dea017486a807b0f5e22cc41a81451cfe416c0f78eed21c214bc0c983d114614386271850507e23bea86fc05d21aa01ec3d98879101e1cf477290db1d66436419381431de9437645a887d0b35436630581a703c207bc0f9825f1dda436477a50db8c16069c0f9832f1dea07840f7825f1dda436635a90d787a20a8a39ec05d21aa01ec39e90cea1ab00a4018802d21a9433e783860503461ebc3da87b3116620ac43c8883108a1ff420881cf039a1cac12f85a90c5e18c478186070d311cf630281a300ba433c75990d70f661cf443c83010ffa073a86bc07b027e00a401890d59cfe3bec28283e10bc6434e21884008e7b182430287b51056)) (q (ReplayFast.packedGroup 6 0x21e44468fe083c301d40d3822b0bf22114447840f2262412c783874b21361874780913303c2183c3508f02a2671a6c0ec90650cf63c0a825c075034e0cbc825513184ee09e4726911b1e0543ee1f0822b0bf241ac84d85c921f63c02846c1a3211921a643488af10e144be3a3822aa25317ec86550f38ea608aa878c5cf0bea1a9430c50dda1ba217286ac5cd212b1d348354b61a16a147637385ed16c1046635d822a818f0a441158615042a0464759820f00ea069c6d98cbd197617e4210805d0a3a10fc1f080c70a1e149c208883d11621eb48948e7f01d2013c7f9802700f641fc0b9808d2129031e02e822b08420c9403a81a7197a32ec09c8137003a003c07480ef02ee39fc89487b50f5a060c0c0882b1162393442287c322363c0c30781e104be09f40638389010a0f64706835d02de3dac058451d80ba08ac21085f9064a01d40d390f30a1e104441e88b10f5a44a473f80e90a3a017465e8cbb21e242547b790d5005241fc0468026a25301741158421221b00b403d50f3947228fc5088727216742cc7835093806241ce446873d90f21ecc03d41199b6604fc73f8059052208ac30a8215041e17e4210873d087e141402790730a1e14a4208883d11621eb4027850500f641fc0b5811906b6067a839c22b0bf20a44297859f0b3a1aec8398f0720fa1d1c42190930c3941ce1f0822b0c2a32f465d8611064e1cec7db85af0dda3c14201855d0e9a119c78086df0ece1d7c5de473d845610842fc90590a1e10444218879111a41cc014803120fe3bec1f085051fda100423b85c90e7a3c02839c22b0bf2108483950d5845617e4210905920e7143c80a8410a0b308ac210853109c614142e985071df63c143a6803107e240ee7c3906a9dff1ed482c8618913741643da48978b961cf6358861889f31ecc14f8879101d09d627c855c84573bfc13a8db304121cf413a8db300de3b94302806b1c9a01b475980551dfe3bd488b87ff1056211411586070c123c0c78384990f8b1454209422b8f8a08ac7764809879a065a3e2c2751b66081c77f422b9dea1cf402a82751b6601b4759806f1dca445c3ff882b113601ac72682650c0a3bfc11585df0c523c0489b84990c621a7c344422b8e7a09d46d9805500de3b940358e4d04ca181411584151dfe18b434d830987a2440a13ac73d00aa002c00d822b082a3bfc65e8cbb08363bec2f190cd07fe100473f857709ea09d42f9860b0c0e3b9478181a3028a3bd444b8eed04ce04fc0e68eb30ff201c44538e4d0f8a126406580851c1a11a418442758456106c77d873d0036002c77f85e3082a100427a83ff0aee433473f8055197a32ec316869b04ea225c0f98eed1dca181409f8eb300e2393413290cb0fea22c4404829f061211a4233910d1c1909d639e801b00163bfc115841b1df6178c20a840107fe15dc8668e7f21763c1465e8ef505f60b6413a86cf1e021d9c3af874f16a109d639e912900ea09d239ed03b112e1cf27dfc8b10f85225e1028efe9073229c44b473d9dfe082439e464d846e175422e864c8e7b36cc77f822b08363bec8668e7f1072182c7728eed027e3acc2f9805d0346181c7818267039a1fe445387c50bc610547df804b1c1a1cf40bb81811c9a22ae04280c68e7b08ac20a8eed1b66106c77d8eff0bc620e43058ee50c0e3c0c8668e7f0c123c1c09f8eb31f7e003c2f9805d0346099c0e687ff105622ac2da85b7197a32ec83681350602143c28d907306ae1cf438d90f30e5d41ce00683e109fa0fe422683089f7f0f8465e8cbb07fe10042bb84f50612119c780869f1f7d20e67768db310723bfc115841508363bec2f181f31dca1814316869b07c2435402e8fbf001e012c706912f1c9a0994865808522061fdc83983cd116605dc0ce87bd026a065c292815f1fd2113c050512f801a3b9434d8eed030241b487b83011e0e40d43fa88b11012037412f829f046e3c0436087711e053efe30283e100ba32f465d83ff080215dc27a830908d2119c7068f01046e3efc72682652196449e80d829e9f7f06047df87f511622024048912581ba097c14f4309a12a0c242ae4fbf8c0a068c81a81cd0602097c7df48399dfe08ac20d8efb219a20e473f5113882a0202881c1a3220540ee77f903b2226081c6d951139dea08ac77f841b1df6449c866c5e3219940ee8928ee50c0a01a40d18ef50456105477f8eed225236cc88991330b6216cc2f185df1df63c048988e4d04ca07343fb87f50ff222cc45888a7106a20243e290d7225e40ec73f80e90082009c04180cb093244de45b8f02a077178c77d85c9207600ec1f9512f88ba44ba452c7ff0e0e20ac4525135830204d2899d125225236cc7728ef51dda181403481a30456105477f91311c9a09940e687f50ff222c445388090f8a435c31686071e0612640658085225d434e03490d2a26344948948db3222608ac20a8081001a43b2897d0ff1c1944b677d912b808a0202889ceb31dea44948948db304561054889512980f2082a893c1451cfd44961158eff224a178c77d841b03ea36ca892ceff1dea08ac0fa8db308363bec0a28e7f219b14148664823917a208c1b450c39d663bd4414c1431b6508ae1158eff10520824861511f8ebe2c3a874c5d3201e3bea861ceff0456447c77286051b6620a489290c300e2393402a90e92197) (ReplayFast.packedGroup 6 0x2ec0348ee500c639346d9825d00da1e6c3f987f58262074406c479b9b6602ec0318e4d1fbe09723b0c69b0d1d1106036912a8803169434441cf8bf6068c86181ce84bb3acc03380ba84af095c1b7825c845705ac0878119803a02c205dcdb3045602ec08c840108323bec8428f050ea21d0c8598ef48803110477a8761017608ac200909c8ba718d43364401a29a110477a8119017608ac2fc8db303e2147c1948ee5203e174a08cc0bb045636cc85a8eb3023239fc0a08ef508021d8677682031b6516a6854840e8a2305dc0ce44019d66046473f914d02823bd46d9851103e23b9208cc119017643cc77684011b6504666d980bb045642d475981191dca43a4288c22b0bf2223c41587ff206a048489841198882046477a4441a1e602ea200c2031de904062fc85111fa241aa05dcdb30202080c7768401017639fa13ec5e921b502ee13e84151b6608ac20c8efb008a400475980e1017608ac6d9827d08323bec0228415229a07240d185f9010201ac7268265217e073478087f70bd2436c4598e0d0f3600cc83c4401817608ac7768db304fa106477d804507c210548a681a30bf2185428284010b5616b42f48f010d62185c44288b10fea073412f82671e061b7c349427d9b66040489c8db304fa3acc8a680bb034608ac2fc906b110a22c43fa883d039a1044132850f1fbe393213ed14d017608ac0b8c1a30bf241ac44288b10fea20f485681ce820302ec0e48db304563bd4080841508323bec02281711cfe050487241719b6601141f0914d0456141420085e91e02450c85e4101845602ec77a914d0bf236cc65c913d218a41ac73f8885028222c475988690fea01b48698efb001e10cc04040bb845636cc772806f0176105420c912c81773b9408080bb023307c46d940bb9dea36cc89d8e7f21d236cc037822b0bf232f465d8cb920d6221c4428889111622cc45888a7113220d441e880d11822084208840f0a1e161c0b88f070c2204644558eb30a26048408f80bb0b3216742cf83d10f2a0d4c1ca87350dce1bb4782855d0ec211042a0886d117a1f540b2827d0a0a4384295904b1df509f6380871903222b6a05dd0e91b66010429784e30a0a438477d803707d63834227816b0176067c11383cd054905c611585f921d241ac44288b1107a1044287888b1132208444388b3106a220c6d9804100de32f465d907d1d6603a482d8139078e0c0419583d106a60b3c38f81150a0a141c8708efb1e0a001401b86e30b5238343b8862f02e23c0c1c4860f04fa1a62825d0ff006e38327e6c6350d3122ae07491448f870b3c08a41019b663b940f88db300de08ac77a81411d664534080904b065e147c12f90a7026e41ac77d8177030222142198e4d116243fc3e188ab1c19040677a8db31e0e44ec8a6822b0bf236cc8359149110e22144448599116622c44538835107a23041e886bb08221e547e6810305b2040478283f1229545366d9822b0b9a173c782914ba10a3bea8a4c22b0bf236cc8358887110a22cc4588835107a1044287852f0a66138c2198efb00760fc285ac419216a3bea8a3c82b0ffd14460d187f5107a073c2888410a28b0cbc09c5143808240028a0c041227f01bc040513da1d236cc11585f90c36221445887f503c23acc03680e921a544ee0f68eeca1d336cc11585c90b9e43a289cc2031dd942d684290b4a26f0114899c06b010141fe00680d6911f08ac2fc888f20fd407e0d182670d4a407a898c411225f210c43c90fd911a43ee35d8618a1cb400475944e580761fdc3ff88b3105620d442284e490d300ec4438885116622c441a883d09cb0fbc1f88411081e139c2728587088615044348516a18b1d2c42490c3a03a186a7efc06d1fbd429e6d981ed0456185428f90670c22429a858d08f0c3142be3a9906aa14f00ec11585cf0bf2439430d8887116620d41f884e9215d41fe08c861896bb0c3c28a8b5c9b6736cc1158421018d174e2e98f0290bb22d442e482f905e0f4a284cff90aba03c427044fb8a1213ea82cc6a10c311ece0d181ce83c3068c2fd90fc818f36cc11585f900ba1ecc2878411108620f443c88b1111a1eb4063906b0b9a173c7828efb0a0642c483f40c784561ecc063851f2139031e7598db300ba078411585f90f66143c208884310f21ff40638eed214e3b940d181cf060204fc73f83dd06ba0bc485a42418c7209023d9d0591d661ecc6d9805d20fe01ec018802d1df639fc28290c0a163012c87d4829874e0e223d9d0b11dca068c4148db300ba08ac2fc87b50f6620ac43c8845111e1ff4207861d039a1a6c12f867f01b63c0a858c1e1214f031c0f58eec905320a48978f06a0b320a478381e11b6601740638eed21ce07ac772482983c220a419487389fc3068c88d826f218920a60f08db300ba08ac2fc80c71dda185475981eb1dca20a409f8e7f20b210fc28e8f050b9a41ac44288b10fea20f485682fe96c3097c450482983c23acc6d9822b0c2a04fc73f905916c210fa2e9d0b10455078677a8db300ba08ac2fc81e10a1e1044421883d10f222c444687ad10523acc28f8f070e9605148358e7f0ba6430483f41e1845618541088ef51b6601740638eed2186078441587b51fc23c1c3a581451cfe41fc02390c10a0a174c8538efaa0ff41fc03d4fe184561844197904b21ca09e48988f031086))) (q (q (ReplayFast.packedGroup 6 0x15c423d4e078ea6073a2d4c8851cf10c8e10180c1082a02ec77a8fd10866381c19185a91dc5381e7038e0b1c1a173c8038885215d3f4677083231c113bd677383231c1d3abe31a887286470184042848d1c1a3ea4420830120de04dc0bb80c8818302ec77a80c106463abc71d806f03ea07c40f68e4f1c92391c2fc86bd1f8a221c4448f93108e43fc6f28ad11c9601140a08e370a0a14b41fe8599089e12d27e2c6191faa1734783ce4b210a395277dd019095d2dd62e687510c352b4601b8f0694731d4c30e432381823bd41918eaf1df6391c72286051c7601941048e4910de1ff442184110a6614c41e88141023e38dc2838e550e9e2b440c98b748f9317641f843239d5e391477d820d1dea38ec06088711cae38ec51c87c9023e0c8c4df85330b3a063277dceaf1dea030405d8e3b1c8a080c724908706163bec73f4f03891a3c0a757c0bb091a3aba77dca391422047c19b89bf0c1a0f1c19882c90e693abe0608a369d5b065c15980b09cf712347068fa9200e22141a48e798d721872459c5cf11551f2651c81211421030677a80c11c7602ec7e8900b219a38dc10481411c91030606081f5018201bc05d912b1e0912c61b5833a82db1f2406540c182da3bd405d8207041212c406082091dc2105c77190cd028239e2060c0bb1dea05b410382090962017c45990751dd201142f1848d0c0a09940668e4d0d7e0ffc0e69103089e1fe41e68847018122ce05d816d040e082420b848d01763bd4258805f0c0a21bc3fe8843082622cc08f80cc91673bac86681411cf512c67578eab1d5a018c30282650d7e0c220b6c0bb11663bd480f816d0406017c7e282650c0a07343fc884720423c140228081002a3f4c04290a71df6440c14f83cd044e02d422780c1091a0332060c177018206742cc84b09fa718142468e4c91671074773416d81763c1484280451dea02047e9901f06163c144598505216e05b42968191215226ea459cfd3028222ca0b6c0170a0a42dc08a816d05820bda854c11f1431429e20e8e0e9c9b099472647c989621f2442c509f9086427608f8412a11f103c847861c9e073aac0308f031d59421e1858fa8a0f30b0c07a5075882e3bca838c609224141a65018a55069a289a2d4c5f9091a018c01b85a91e0d187e442861d8c3e168c30e504b81c200cc042879ca087142c44048ad8e9622b281bc2cb01e940d62258094a03f107475a501386fa0cea7fac45907dd3fb61f785a3081d3bd60369001001e04e418081351fea3fb4020803f008a00a405d820703ea404c2468ef51bca392c722845919761fdc7c983ed09c603fc2968191134d404e51b8ff580da3fb48008045001e02ec09a81772016081c0fa848d1fe9402e20b8e4a9feb105c7758ee30c0a03327f6d001007e0114014800f00da02ec09c83011e0a3fb47278de51c9617e478388331f261a544438cbb1faa391435e81ed1c8d3fb605d9001008a3c147f5c48d146d3e1e7c38fd488d30234234876c9f633f542e7803b1f613fa62fc840e9fcb01848944fe18bf607327eac5cf0c313f4e20e8ef69fa310747274efb9f8a1af477d841704fa3bf27e2c41d1ddd3f062fc86bd081e406425940cd80c209940e6907101993ea64478f5fa13e32ea1a9c3d106a53c1e22c8ffa9e0b107420b8efc9e07181413288bd917a223a780c5e907fd3bee35e86b71e113bd63ff8e7b1c6e39e4776ce0d0c0a099445e4ee59efe1cd2759c6071f5139fe246848b1ca539360659071039922f64229147039922d618081369167107474048b180d24322457c603202514267b78508915b17ec83a422b808e08aa455c5fb203d22a62fd90c4914f17f47f0489f80e23f0244ec0711fa91fce03887f291331d6c7af479b87c21e6a43fc075115521e602b91288c9b1a7c326487780b6432a439c3e1210d21c603490e690df01a488b486d83423f92431c7571fe920c62f188ac82cb05440b2417982a605e20bfc15302fd06c60d081b0836f06840db41af834206ba0dac1a10369059e0a8816682d305440b4416182a205820b1c15102c505f60a9817c82f7054c0bd41cb8346072a0e6c1a30399039e41880e68fbf20c43ef47d390621f4a415c87f10c5204641588108f9320ac3e447b590561ed23cfc8790f3d210e43c88428f8f21e43e347c190f21f023cbc89d0f2d213644e884c8dcb22bc3724817915e205a3dcc8b50f711ede45a87b68f9722f43e54857913222a2423c8a710ad1ef645987bc888f22c4223400991620022372c89f0dc9150643b8540904f21c42a0482590e615023e5c86d0a811ee64378540888f211c2234369904e0da23dbc82506d1039e3e580e6810f1edc04347978f72021a004c79700111e7e3cf80089c1b18140348db3891a103a65ec063223532ee03490349973069483448c18eb2410a0d9c5d70365223e0349036910700e4805476d87c63faa2c7c7570ed914ee2c7853a907b0f847f64835834a3f4a410c3e11fd103d60ad80f48de71d64379422583520892226c3e3089905d60ab8174838f06940e343fd87c20ff2201c3e1080519063ad86408ed71d5c3b547698eae1da23b3c7570ecd0b360d582cc89c30f94270418d82b206323b7c7570edd0ffe1f083fe87f70f841fd424183520902406c3e11f891ffe03180691c891e6e23783fe84bb0df41bb83328177) (ReplayFast.packedGroup 6 0x395465d8f0b068600f40da47c3840e3d5c7408f4708323aac7408f4703f23c2c1038f57198238d401a85d11cf6080c79b81ed1c9e1f0c72380411ea61a6c7538ff70fe23f0c1f78eb5889e130a755ce811e8e01fc7274e81886644da73dc5fb1c1d393e0358081040e07b47ab8f151982393c71a801d00d610e47a98ad10a5e20ca727ccc11c6a07e478580350ba2080c79b8e4f1ea62b4441d87a31fee06d47538e79859e0b5c7ae85070229393e0358e3a9c973eec44387530c35391e01a85d11e2a17ec79b8fd5110e22147c98fbb07e23fdc0da84e31d4e0b3c0208e471c93007408a4e4780d614ba660c03f0112391c7a98cc103da07e478a8f0b00d6444c2e885fb00d6186429788849c8f01ac01f8e3b8872020271bc03d0ba218644438f931f760fbc801844f044e41ea707c1ed1e2937963508f5a998301ac35186bd1eb63c9461dc27b11411f0e01f8e350d7209d2242c03d07e206d427187c285a71ebc3d68fbb0d2a06d480181cd0f660e44169821907661edc40d831688ff11fc2a38484867f1a542978cbb003a0cfa445c60500d2068c34a90070a5e32ec208808302460022377c60500d2099c24588bc8a5f181403485018d2a42940e644b38b9e40ec568445185060d4e3078fa684eb3e1c5684273878e0cd2122c4df0dde03d211fc50104e903061678112811718441978fb680bf022c02f80c1017608fc71d8067082a07d40f881ed00fe393c7248e470bf21af47e28433110e22144448e4b1f26401c42385cf15a2103c6f287531dc2050471b816b0222007487a844f096a1664297423f811630ec02f806f0392030420a80bb03ea07c40f6807f1c9e392472385f90d7a3f1444388851112222c7c990072042211c7e584331c96173c5688de5048a19e43a9823f1dc2430471b803b1f623fec227810304e6097c0e8829f0272089c00e80b484e7183c7d3830106a508fe35e85f90816103c25984af1f6616042b0845708a213343e58825100220141e882a3054a086411f835f04e5091605d8e7f1cf1022e02f81f50115032635f84ae8117017c0f880630176123402f80c1082a3aac2198e7b198232fc77b8efd1dde3b947758e0f0192115c784834906a20d3c50a8a27140607441df82c107360e2412286390115032605d8415091a018c7758e0f095e3b9c429800300763efc80380c91d0210340bb816b033214ac75a4eef8176123452a4eed877e0f7a75ac48d00c63bac70784af1dce214c001803b1f7e3a0406490c1023e3ad2775c03708b23b9e257885510a63e4c8038fec9dcb02ec75580c1082a10cc73d86bf1ddd39ee031848d0bf2103c80388851dca39ec7ea87531de539ee35e8e7a9dcb17e42079007110a3b9435e861c9dcb39547754ee380c632f413491069dc31054271852b07d612845354edf85922302758c2230b8d3aae0f6805e9cfb3bec2074e7b9dde1d4c7744e798dba294a72bc50b080539562fc85cf2121394e31e808b8116089238fc39f07361c7a722c60d1dc936ce2ea8085006e08dc0518f9f07dd16a60cb8fdb02e9139e22b8ffa89cb15cc3b3432380da416a18fc31f0271037e03281e080bf030421e80c1082a02ec191805f1c9e3b9c77780cd80c23bb202fc3230182105405d80cd01be017c7228e4700ca17ec35e88711cae10cc72585cf1faa22ac4428e530d2a401c30688b10dce1d3472a405f8176030419180cd082a017c2728edf0d7a123473c44e58182105405d84e51fa23f92272c5fb082a139a06fc41501be39140328db302e1037e02f85a91dbe1af424684e4819b0c8c060807d082a02ec06f80cd187638ec7228e470bf61af43ff84331c96173c7ea88850d2a401c65d841106021c9c7e788691c6d033605d80c10646105478180cd1dbe1af424680631cf317e42079007110a3f542198ee2819b02ec24680bb082a17ec2448301026e05dc06684e79c1a10cc8038e7d1dd5122620a8fa881bf01f420a8e79187638ec7228e47034617ec35e87ff0c3a221c4428f930d2a401c65d81cd111e10441808261090e12247e781391c6e037c2198e4b15a200ec7d8879d09ce13343cb88249cf316a476f86bd091a018c272c5f9211d0c8e06084150176080c19184e51c9e3b9c77b848d210d39460b5811289cb0c8c10180c1082a13947228e4900ca0c2c7038db38b9a173c78344e58646030405d84e50bf2080c770875308663b8c2e7805f082a186c44290071b65139610184150bf610cc2728ef31fa63832272c05f082a3f440f043238406030403e807f082a02ec1918c3b1c7639147278e490bf61ffc7288de50866392c2e788a91c0e0c0409c8137003a03a471b84e510d207347e2825f1f7939461018e490bf610542198e4b0b9e2b4445488331f26395c34a9007110e07344478fc504be39fc34d86af0c1a419472843238182105405d83231d6a3aac2fd8e0d200e22142198ef51d610c8e10180c100fa01fc20a80bb064639e473d8ee71dee12347d4834914a939ee05d8e7b1dc6123403185f9081e3f4e8038e7d910a3bd273dc0bb0c0a39ec779848d1c1a173c7d4883f200e0c047c9888502723f5400e80e90d5e39f477c803b04963f4a73dce7b01753f4e1f7844f01693ef605d869b0d5e1ce4785824b1f7a02c27e8c7fd1086383277ac6b91fa939e621980c08b53383480385a89c17)) (q (ReplayFast.packedGroup 6 0x7840d785db03e63d7479b82d51d4e3fd602790428f37012c3cd44959eb617f40e78de100ba1b4c7928d6d0062405c03d8491092a122c3d787ad1f263eec34a90071dc2104478a81e91e1617740f0882587e20fbc2b284cd08c621344124ead82d6418a726c6d31e4a3d6c0e78de11cea3ab479b8e4d0d2a3fd40f98f149c9b3ab479b9019039e37843698f2500ae3d6c3d6807b1e1238d404285fd093207cc7268f14a033073c6f0802f03fe3c2a756c1cf1bc23ab4805c031005a3d1c8668ea69d5b3ab471a81cf1bc23d6c02b8fd10f5a401c7848cbc9feb17fc43b4fd385ae3f4a756c1cf1bc21b4c7928f5b04d2015c01580851fa21eb47df8eac9fa3073c6f0807b028a3a9c8668fc588363d1a3e1c1431db11b4e36987c29d5b126406546d3882a073c6f0841f1ea61b4c78347c39eb607bc78a85ff040a3cdc0fd8f0b039e37843e18e3500563ab47e88f530da62d8473a8fc51066051475384370b4243342648f47089e3fb62ee83ee9f8b1a540e68f031f892d862ff802b16c13f6e0a28f369fa7176c0da4fd1839e37843e18e351f7a3d6a7e5c5dd1fe93f1612f8fc19f723b627dec5fd1f6f00ac7d8c48b202d3e7e16083349f0f073c0a28de09d5b073c6f0805b03de3c523e1cf5b039e378410281ef1e6e3c5402d81451d5a3a9c73a80470f86229a784c1cf1bc21f0c20d804b1e8d3c1e2d084c69d5b02240e78de10286051476c8ea70302011c0b58eac9dfb05147534ef383023b62725c18100e240fa71bc25f11792d861378a1580f640a40e6488b839e04fc6f047c3839e378420a841f0836392a280c599033d08ae08e8a14839f073c79b822b0bf21402115c1cf1e6e08ac280c2091ead08ae115803f039e3cdc3e18f251dfa140400a806f00d63c5473a8fe50fee1a547dd888509663d4c21c81fd1e16222c20c8f4708de0ff405a8505044e3a9c01c886c91171f0c7928efd0a0201bc78a806b1cea3f9434a888521f51406115803f01023bf411587c31e4a105421c84331ea63d1c2598e37110a3c5434a8069019a07345b08e748457073c79b87c31e4a38d41158ed903fa08240f88f0b1eae3c5411880350bf6019443687eb0d2a432c73a806b0a0210544454501839e3cdc0f88f150f863c941158ed900ca08247ab85fb03fa3c2c71a8035046221b43f58695219639d403581cd04be41fc040422b9c6a073c79b87c31e4a07f410481f11e163d5c78a85d10bf607843f58fbb0d2a221c7f28e7504563d4c259c6bd083a1862115c4390a01073e3e18f25039e10f47798f53045638d410084b31e16095c76c82312002276402284171e8d12ce08d87c31e4a08ac71a81cf067a08040fa8f0b04ae3c5419b823106162752115c1cf087a00fc8008ed904563d1c86681411d4d08ae0e782011e1600f42ee81f51e2a12cc78187f71f76400c7cf81b5044e3a9c167822a9def105c0664ef3839e10f425987c31e4a3bcc78a85a11dee3c2434d83d11f0e39d403481cd0ff2408414e8e471c6a08c47834f878f863c940e78f0907a21a6c7798f150b423bdc259806122053c262d081cf087a131a77bc43d0f863c941338f5b0d8e131a779c1f5039d39e6858840e839f073c3a98f569ca301847794e3788461f0c79286bd04ea38d47ea8885200e3bdc71b840e896712cc2fc8f56896718140fa8f14839f12cc78a8605039e39420f0c0350462400a0e7c1cf1e16176c2ee81e0839f073c1008f569ca3073c7ab84b31e2a39e476c8f030fee3eec7288f0784023c2a728c1cf1eae39447a39085219a3d7475382d91e1139463e18f25007a3e7c0da90031d4e0b3c16b82311eba38d42838e509cf3073c7ab87c31e4a12cc78a80691e0e39d486587f71f763e1c7a382011e163e7c01e8ea7036a01040748e789f3f00ec16a81b49f0f073c7ab9085219a3d74753820105b23c2c784c03903693c1e0e78f57087a12cc78a850180d201b43e18f25010200340148043007e3c2c71a8231200614043f54f0380ca0c2c3d94efd8b9e17340f0cf47210a3d720e7c4b31e2a17ec3e18f2500d2073c7a3908508663d742e681e11df71a5444286bb0c2d3bce0428e4c839f12cc78a80690bf635b42e7841920d6073c1858ed910d201b408080e91d4d12ce3e18f2503ea3d5c7798415087210cc7a98f470bf21af42598e351dee395471bc0631c6d3bde3e18f250d7a17e42468e379cea38dc0f38f0a9deb217c4134ef383ce3c2c77982d522823a9a779c1f51eae44fc02280431e8e3c2c2e7803d083206d47e3906a9ddf3eec44386189dcf12347e04ee580d23b86302908c9d57173c7a34e8183e63cda73dc16b0331393e2378f529c973d4c7a385e30f35391e03590fe9c1f010c0404e078bba400c7c683f099831af47a947c39c1e080c79b87c319823a9c10381f91eae3c2c2fd8ff70ba2392a3e1c7c31e8e081c20c8f568f871f0c0fc8f0a8f873304753841504063cdc8428f5d05b21f0c73a80610072176c0da87eb0d2a07841038f5683c344ac0f0806d1db133063e18e7500c601040f68f151982443c101806d040e07e479b8ed91eae3c2c43785d10fee3eec703841d08323d4c7a390430a0a3d741fe82d708de06d401a8e349c0f0c2c7034cc188663d1c21e8f5708723d4c3e18e7500c617e420a848d081e20fc42291471f76173c10181f91e6e) (q (ReplayFast.packedGroup 6 0x393c2288f1505761fac34a9007197610442878121067e3b62228c1cf1bc201742108e4f1e4a030c24a8451050607ac79b81431db21fd444e4e4f805e1fb47ad4879839e06b40618495011230ec107883d8506035a402c05900f5200602d807a85773d5c0e78de1005e21b41168239044e17440da849501863c9413d81ad017a19e46b681c90bf608441d98695110a186434d83dd05750ece2fd805b1fc21ecc15f83b30f9309c4402836884f3060409e426d89d21f22061c2791e2a181413681cf1bc239d402b80c31e8e00c403d87ad0d2a09e478a81cd04be432c7929007092a38347f18f528a2f16f438d426d839e37847e280c3818609e478a81cf1bc239d402b8d6d0a2e38d486685051eae3f6c785802f04d601ec20a84291c9e20f2135c5d1005e17ec02b87af0f5a3eec34a886d036a21e47f087b3057e0e44135826d1046200411e4fdb84f23c54061804f219a3d5c28285171c6a39d42f88a392216113c23784151ea638342468841108e1ae42574fd19eba0bcc2858eab838e100c660c0af0225145e28b8f570186013c66090431eba173413c8f150bf6073c6f08e75010a00ac02b84950a0a442c1fe85ab0b5a17c42278f0b1d561ebc3fb807b039a21dc214825f1e4a3d4c36586929d57073c6f0802b0f7a3eec05081b502be0302660c2791e2a073c6f08e75082a3ec43d69007085638347a94517a19a030e75381cf1bc2030c7ed40e585aa06ba061cea719823d5c13c8f150bf6073c6f0833d005a068c73a8057207601ec3d686951fc21ecc13680c281c717c475540c3805a015c03d87ad200e1ebc80b8411092e030c3ce80e101ca038c18b881f0a2d3a06210807a9983073c6f0802d04f23c5473a8057092a181c30282051e4a432c3fe833900f6107c20d8f531e8e1f0e363813a8e7b1ff420a873c84f333047ab8e81039e37843e181cf1bc209e4792908f1e1600bc6608f571cea015c7e887af1f763f4c7ae81451d4e43342838f47218217740f08e34890b3d1c2ee8484a11f33040f48f56a03f0e2473ec6eb059933060e78de104f23c9473a84210bf242947a3908f005e00ac7858e3503ca407c79b846f198239f2847c5f9039e37842108e75202e12347a9842b214e17242e885cd1e16423c7ae50a7839e378421085f91cea015c13c8f2500f60ce487e50a58bf2073c6f0842104f23c9473a8057212300c483ac07b0672223482cc6bb1fa939f60e78de100ae18f478580510be217e4210901f089e4164885842b1ea6123473e5059839e37842828efca03f073c6f0880d147210ac2828f531d4e123401690169eb717440f04a398be20144201476d811a1db231ec5f9084200bc2e8907e898f18f4112427984f207bc7ab42799cea073c6f082790842073c6f0805703c63c2c017807a84f309e40f18f0a84f31ebc7dd849504f2183c0e78de1005e17440da82cf03d63cdc7e98ff71eba131c75346a18d3628e2263c339111a12540e78de1084217e430c869b0d26141c260c5bd0b5a1c6a24ad01f039e378402e81cf1bc2130471a9075111a0ce47d88e75110a3d6c24a8f570d423c2c77784c71e493bbe2e885f50d4a3bbc0f0501f9eb641d424a8f570d423c2c2e885f520b13ec6015805700f51a867ad84951eae1a8480f8339111a41d42608e351eb612547ab85f5039e37848488fb0a03f073c6f0805d20ea073c6f084c1203d3ede015807a898f131c76c8f5b092a3d5c2fa86950fe63ee418082770f663c52263d075039e37842608e350056016403d81cf1bc241d42608e351eb612547ab85f5098e3ec67db8f52898f0ce44468fb11e16424434d84c6a12341d47ad84951eae17d430c8fd50b9217347a38f5d0856423e2818eab80a2442a263c7af1f26168424a8f57098e423c2158eaaa11f41d40e78de1098238d401584c5098e113c21583ef1e8d423601585f50d4641fe77f807a9f6312547ab85d1039e378402c9075098238d40158f5b0bea3ec403d5075892a3d5c81dc1cf08423782260c4951eae073c6f084210981406622783ee9f630ce444690589de7073c03d8de09cf340fc6f2c1cf1bc204fc779486984de3f8236cc2ed021d13060e78de100ba3d6c24a8f570bea35b4260804b008e3d1c75385cf0db2186409f88688db312546f28f568983073c6f0805d1eb612547ab85f5098239d445384991e2a405c7ad8e75093212547ab81cf1bc200bc73c8f0b1ea61a8c52981e30db13c262e788249cf3073c6f0802f00623c2c7a386d38be210ac3cd44c18112073c6f0805d1eb612547ab85f5098200c40168f471d4e43d4227846f1ea61a8c2458e7c89831b4c7a38e7909823d4a73cc1cf1bc23d6c24a8f570bea3ec2260c42b0b4211bc2604e4d8bea1a8c2458e788da73d6c24a8f570bea173c3698f93110e4162369c089092a3d5c2e783ef089e43d475384951eae173c0e78de100ba3d6c2fa8d6d027e21a482c44fd80e243b224ace4d039e378424a84151e12106c20f8f471ea6433475381cf1bc204fc76c81810b4214d40cc819d09fa0e7c0ba44959eb617f40e78de100ba1b4c79284951e8e178c80c8f1504ce1bbc0e68f530ffa10b419c879b203f01ec0158e34a03312547a38f5b0bfa073c6f0805d0da607a47859019005e3ec47a950198bc610b43cd8e351e4a073c6f08f0b005e01ec3d78fbb0462) (ReplayFast.packedGroup 6 0x3c2e034860502ba05643fe8fe51dfb07348638c569de7056c0ae81a7004e0f847798c231a6200dc77e8cc303ce07a45f78d55084e01742fc90749dfb08c44654ef39db208cc4654ed987c23b6411b88ca9db3056c0ab8c17181217540f281e703d2304c5e28c1f0062109c35885f90c32221c7c983f109c605140888c009d57309c61185cb06e20e0c12c8c0f02b60de40ae8c0b0512099c75382331812228c60b8069083222aa753c15b02ba242c48480269cf308cc6044e35808601345e28c01028a07946094de19f0a2ffa0bdc11f02f5218e2bc83a710c5373e04e816688c7194432e85c684c712842b0809d02ce098c2314d718eb618ec2ae4d6f8ac60c1a6b6c129025e009a61dc1d9041d0a3e179828e975308841464b1187c20f8c23d44638ac2118a54ec65b0c9e171a388c70b0e22171a445c5b70b561c6a43cc661090521ae2f68ff5221620f6055817490573ce420d8dce8e571b0c39548298c6e1132411c3ad0ed5206626684ee85bb15fc16e428f8bde071a145c28f06ee0a2a409c66108f5201e0e883368f931bf437f8b9e8f4f15cc7ca479789ba03d22b5c3a11f290d9e04e823c82d30e5c0b487010fbe22e41b345178bce145c338453f864a01d47d1427184e21fa4403451385be204c40c8823105614fc27743678c9215ac3b142dd875a3e52114c36704520b72231c44308c513ee32f86530b8d12161d5848489ef17a488544958aa61202243c5730ed5117e221845e890b15cc22244698fbe2192228c6fb0dfa2d12222c6631f290da63d3849a86270eec1de8ab28623183439a430781fa0592169c37704a90b4627b855c82d30e442b2809d020a05a2131c84d0fb5098643588be845f11342ae41cf8fae1f3a0c5c1d1050d05ce5888ba9013a2a720b8c05d00d2019c6d141238bba0782061c047022e055c0b9855c810f05c404386051e2a07cc0c54087890e3bcc7558f57018611440b880bd039e37846b680871db2098c7928fd1031607cc78a807b03421ebc3d68fbb0d2a401c8018cbb081e1044117822906260c4409183690f3a11143cb418b8186073c6f084511de63d5c2438eab04c63c947e88e35011206b424a820b00e620f2043c4871d563d5c24a80c308a205c405e86791ada01c416987af0f5a3eec34a9003036a021c1c88f2503de081461d8f151e6e38d465d81cd05a208b418387c8810f1254061808705a61eb434a88290f5e3eec7c982611d4e03a403884871de63aac7ab845102e2073c6f08d711ade3f4471a8089008e03740c58485008e178c23484fa890f09847538eab010e17742ed8f471fea3d72169cef31eae3f6a131c1710186144c24a42619d563d5c061845102e2073c6f08ef31f0e3cdc1028f2511163b6403882611fa239e471a426184c2021c24a81710c0e172431642619dfa125406181711f0e3cdc0f98f150c0a08147928ef31d5606847ab8451017a073c6f08d6d0d361b1c7a9807b202e440c3d787ad0f62121c13082630d2a408465d82a5046208bc16980e106221e743cb836885a7021c0b88f871e6e07cc78a86051de611447ab81cf1bc201ec3d690070822143c7558d6d05a617742ed88790a613bf60b88f871e6e07cc78a8605040a3c947798eab1eae11440e78de1079a01ec3d787ad1f761a5465d81cd06020a4c7da81ae9de712540438171039e378420f8f530d8e3c1a755c171039e378478581ff1e6e3bf4061817103d23c5430281ff1e6e3d5c22881cf1bc23f047a3841b1de63aac3d64fc1a19a05c27abc171039e402c6f044fb89f6442a043c1710862021a414c4510186125412f82831e2a1be630281cc8c5f1c6c38a82c11051021e0b884950186021c792851384f6081479b80c3039e37840a18fc0810f073c6f08f47006205c4315841508a2125430380c3017a35b47ab807300e23c5476c81a30c0a40ec3d787ad1f263eec34a900710de32ec0e6888f08223cdc091831104be098428981ff0f3a1a4c21b8f0b088a18bc7a985dd201a3f2c1f881b50df21b940434f579e8e073c6f08031082a11440618f571e1617747e88e35011240ec3d680c31f8a125281dc4151fb711447794fd18fda07827e2c52f01ae0a0c78a4f579e8e073c6f0803102e2105422880c303d207fc7798f151e6e1eb43028eab8d2a401c78181cd0f66104476c8e7584be0c046f2c50f0fcd11460e7805d1bc105c60e78de100ba073c6f08de5005200c4016802b1e8e3a9c71a81711eae17e40e78de10842379401480311e8e00b4753802b1c6a3aac20888850d2a11420b8c1711e1617c40e78de11eae10842fc8e749d5705c478585f1039e37847ab84210bf2210c4468e759cea0bb42828eaa9ceb05c478585f11eae3cdc5ba8fd0998333040e34de5839e37847ab84210bf23bcc3d68695200e114420848799eba140c7a347e7830201c43f344518a1e05c478580c3039e378443c8de51db211440f28f37028a4364753445181863c5465d8301026e3f3c2284de5839e37840a181211e6e32ec0f28f1490f3030c03980711e2a3b6415dc121197505c67ab80c3039e06b42e882bb00e605c410847f58ba200bc3d787ad1f761a5443681b51fc20e4410c83b282e3030c0388ed900e63c540e78de1084201740b8813f1d4e428c3a68f5c88a3379475342bb839e37847ab84210bf2017406188791c6a))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc6378b0d0e2e0d0c373833315f1191e2a5855b09060dc40ab85570ede14343238aef14f22c3c5848701020a321a323c45d1e4a343c69c8c730d8e0b64579864715ed04ee11b802906e20e0c12c854b1962016c427876f198e24f4303855b0a962ba4363911f0276120a574c55b0a96120488f484f846e178449e884f0c0e1b1c09d862d196e10542ea83ef204601ea49ec60708ba116c65b87c3017524962748b08901302fc0f4880911fb05740ac828301b9202647e80bf046e126c0148c3d109e021436388090f5e1ef4051845d196e10b475a480980ae00a4404807a91fb07a40f98cb4912711746d9484f86e20e0c12c855b0a96120405d86e188b6276a34fc6e10f31193627482db15e1192e7dd880a864b0c94028804517a90c965f18043196d02fe1c18379017e0a967c2828c853b0c9483640bf89360dc41c18259109e39e405f869f053a0a945ea864b11fa32c2325c84f053a0a945ea83710706096424d80bf0d3e39e4014815d02b2192c7d3864d03e632d449287b1204224f4449492580522024448c05d00f520260a28c65009e106c65b464d80522f5410a8cbf064a323402c864d00f6109c09f8cb7009e3192326c5f50b961a7c19c888d0c99192e2f9860b197e01742e5842120fd0a9640483710706096424d884f017e18c473c869f0bae06cc3f788912042192c3bd82a490130a741b8838304b2126c42780bf1cf2152c2a8855b0aae22640148c09178a175c80187eb0d2a2024605805b1dc12026318869f1812175c01490031f76221c3f581a10022004c1b8837f1012307c30581f3182617f43cc86e10b8e17843148c2b05ee0b5c57948098bea19362108618853b0dc41c182590936213c05f8e790c9a30242eb869f0052055c0ac90030fde40844898bff04d2202414e464d8a96156c24d804509060dc41c18259109e02fc34f8e7902ba056449281b30fde2244810864d127a034c625493d84d20a7a492c04502ba056465b845d15d209a4449c0d3187902fe73c8cc50bae309c014855b0a9606cc3f787f10f7e3f0c4498045009e2fcc64189250902352422d80be924b056c0ab8159028a04fc68f8ca70b4204cc48ac359033502fe2ad85510a96155c0ae815915d22abc05180bf11e703747e44893984e00a42ad81570a96120c69a845d14f20fbc1f9841b17e6010407f8c82909f0dc41c182590ab6056c2a5815d1146120c4278d35184e117411b89da909f152c2ad815d02b6228c241849b06e20e0c12c869f009a010c0ae815b114600a40df884f046e224c5f18c7311e6334c47ec2670bfe016c14f901b039923ce0ae815b114607940a28d0e912708dc0ab845d0baa19345748a7915de224c1338fc307de0fcc0828c67179a07a42138c7a909f1a7c3188043178a213c71a8c0a909f05740ac82670bfe016c0e687f910721a2406e849917fd126e1b8838304b2056c1bc815d0936213c0d281ad114624f401388fd11e608dc76c8c27182e302c75582890d3e099c60f8937040218ac5e2841b125923ce2a5855b09060e0c0ab83791846359469889150512337c1338931013a23ca48ac5fd006e079c0f48bef1aaa106c02e807b0d4a226c7ea48fd86e20e0c12c884f02ba056c0d288cb004d213e24d8371070609640ad83790a96057442789151cf223f414481a7004e3e544928775124123f673c815d02b23a9c47e8d6504d2034c62b48fd9d4e05740ac80dd02b6057448b81a7004e0f8447e4e799de639e46114915909e126c1b8838304b2156c0ad83790a96057424183e1004e069c1448913122e3a9c779891518453bce11882371985245e48b826904ca338a48bc55b0aa2152c2ab8c3f04ce3f22489c15d02b20372427c49b06e20e0c12c855b02b60de42a5815d02b233fc6078d031966213c11d848307c2009c0d3828919963a9c13788fb81ba310a24dc371070609642ad815b0a9605740ac849b19fe303c49e8cb30476213c24183e1004e069c47d8ccb03661fac30280690d2a073412f80dd122e0314621484f996608ec0ad815d1226116c22e8cf719e60f8401381a70b66213c1ff493d981e33fc2ad815b0a9605740d288a3004e120c679845d11b524566058bff181209941198ea68937126c1b8838304b23bcc0ad815d122a08cc11b8c09034a24f40134f37891a378278ac62b087d24f611b815d02b608cc60488a30a96156c2418c0b07060de47c2828717fe24f41328649126124f6605838306e20de42a5828717fe09947ca893c923340a403d491586e20e0c12c8ef309363c542a5855b09063e1448c491382b605744898915004d3c96792845b08ae305a792cc1b08ba34a248cc38302b60de40ae8159050e3a9c47e8027122e23ec792891291fb056448c891511fa3c960628c4b08ba2ffa78ac371070609640ad815d07c223240134f0b8d26242e7c282868937056c0ae8c230936009c0d28cc304620dc41c182591191213e216842f041d126e1b8838304b23bcc66f8c230cf205740ac83e11a6200dc30280690936330c11885dd2006213c3f5449b99be01a430283e11a6200dc0ae8159093635541008bef083601ec3d6884f8d2a432c77e449b99be01a430283e11a6200dc1c1814f02ae0de420c85cf1e163f0c42183f107de2b4420784110aca115426685870f72213c24d80bd04ca0a1c479809d1215) (ReplayFast.packedGroup 6 0xe0c1b8854b034a170412986310d9a10dc33786b590121daa318c3710706069412985c1034e06bc00385df181e156c1bc854b19ee18c4679847d08b219c43608d03051224bc34389748c630694659837106fe43342188c6b2216140c68382fd05b6234229fc15b02ba43aa268c48b0d4e3baa24dc5b50ce910ee649853f199506be0d78cf3181e0e0c1bc849b0c0e182c6818ccb051213445ed80430082193421d44d180d205740ac841b16c223ea24dc1af19e6001c607838306e21344020804d17b6094c24d86311a051a7e20a84371f7a33da24dc5df0ab6152c3608635093619c421b847c89a306bc00385df09a21b0431a849b086e10f48028053037619c2268c1af19e6001c6078d0309a2010c5ed86318baa33dc2128fbc8bab177c36684370c5913460d780070bbe014c21e862d035e014c6798007181e1b3421dccf7200a11646598c6b06e20dfc1048cef05ea0b5450041af8052001c2ef838306e20de41bf8051008a013c1298cb317b631ac21881af036e33dc21d8ccb0c5a07cc67782f507be0b5426885030cee198441044d186e2152c683876b0e9e2cfc3bd8b508937177c22dc6c10c5910ee302841f202e12347d741b788620dc42a586cd08da20243b58672835f31ac5ed838306f205740ac85f30c0e182c6818ccb0512016c09f8c93017e143c836830119761ff44218413093223ea05fc15b02b204d2003c49b000e33fc60780bf19e601440228029035e33ec65981b30fe20ce45ed805d1d0106be0288cb319fe303c0d987eb0d2a013c635804517b600440098371070609640ac81b7035e182c6658cbb027e0c048368c92836f10c46078cff196608ec6358371070609642ad854b06fe120467b882108b6140c68382fd05b62bba0d7c4310bc632cc67f81b30fd608ec2eb81a118d60dc42a5837f035e1b1c404876f1a0e0bf416d875f15ed06be67f855b0aa2152c2ab88991a06171c31885fd0d3d02fe0038c0f19fe126c2ea845d017e08ec659804317b600a420d83ef10661a540268c6b00862f6c0ac813f028a324c677906d03ca0c0465d8cca817f152c2ad83e70906001c6078cff08ba126c1b8838304b202fc021804d17b631ac0d7814519dd06be0d78c6b05de24f457741af98d60f9c2a585571a0e143449240bf8a96156c1f38483000e303c67f845d0baa126c01483710706096405f8bdb196611742ea81b30fe23f0c20d83ee817f32cc0ab8a790052010463580fd02ae06dc3f88fc3017e0fca003c49b06e20e0c12c855b0a96001c61181af090634c421d8bef008639e4268863308723512319c45913b51346268864d1a8a105c2468afe89a33e1462b44478c9a351221dcf85000e126c0d78d310052308c21d8d55084e173c62b8fb1067222342fc90fa887734c420d8d310876330c44887ad0d2a1344223815d02b2181443b8efc89a3016c223c1e919bd10ee09187f10672017420d807a835f308c0148051008a013c73c8cc317de31fc21d81af005204fc651815702b2017403d841f028a35148368d1b0b4224520d7c7af1f76400c0d785c90bb60b3c6b483710a060fec2c78676887701145f78051198600a419287af1f763d6c2188d54864b105444840bf81fe29e2051c0850145001e1b8838304b2126c05f8007087608dc2ad854b0f860c9424086e117cd0c9600383710706096424d80bf0f8610ec11b80290ab6053c0ab854b02b2127419283e70baa1174241891114f22abc2d08f8516162f242c285630b36021443d80a30f761efc41b83f3109e002426887cb0c66124c223432586e20e0c12c849b017e001c3e1843b046e00a41928be30342013c0d9884f1f0a2f2404286b4909f05740318067179243b45e846b58d6a2f323e1c43b0ab6152c02284830f8619360ab81590c991f0e02282371e4a276a326c5a1033110ee014855b06e2152c1bf8bc5008a010c0208483182e39e460487c3183e193421d8f2504122c3460982f5069e2bba21dc60708761b1c404464d9802302460b83710a960dfc2ab8c2b05fa143432648098bc218b23e1c5d50d6221b47dd8887083204ee2fc8618800f001c05f849b00523e145ff8647183e181c09d841b083e305c3e18c1a827700a43238c1f00ba01ec3d787ad1f761a5409d81e918161814865413b9812175c73c90031811001e24d8029000e04ec32387ef9f0a314a323c05d0d62172c21085f920fd04ee02e82370052021409d86471a5a01440278cbf18f606840d986b58fd61fbc00487bf01f2027a323c41b112504ee35885cb084217e477f8fb0800f08dc05f849b00520dc41c182590ab6055c2a5837f027606b40d085d703c21fac0038647090201747e8841b083e34a46a6804f05fa31dc16d8a7715de026c07c80088c8f04ec2eb80bf093600a43238371000e08dc1c1825908361b1c30386b5106234e235ac6c70a960dc43b786b50ebe2c52003c5d703c21fbc3df8607046e00a42f088090146001c7e88415109e1b1c316484f846e0dc41c182590ab6152c24089da9013175c014884f1012113c2818820909f17842eb86071e4a1b1c3168809882a191e02e8fd0827702fc11b849b06e20e0c12c855b02b6152c0ae88090276228c02685e5037e07fc2418647109e1174687814518e5213e1b8854b1f2a213a49ec15701fa29e2427c15714f22bbc07e8aef06f2)) (q (ReplayFast.packedGroup 6 0x9c0268c7b01f60fb63d7807a81f73e4c3ce80fb07d92c2e60f8beb1a8229dc02e841f005601ec3d787bd01461fba53bc05d083e00ac0ad815d02b2116469688a3197e08c403d8fd10f62168c8109017091a128c8928c52854b1094152491380f640a4770484f809e31da2eacc77028a344a152c1231f1a3f2a04dc5d507060de4152809a853b056c0ab804d0db106de14e8c9e813704ec0db8beb0baa356460f805302ba056448981a7013634b420d8a768137014c60f80070706056c1b8815d07c217a4451846d004e094c027884f013529de44880dd18a5213e215884e813731ec65f823103420174015837102ae0dfc6ae82fd0bb60b6c0f08aef14ee03e43f5809b0011244e2ea813b036e35642fe8beb00ba014c60f802b02b6057466d8267039a1ff419c807b083634b4451820e91fb302c6718891187d06de2ea8f8500a60e0c1bc828d02ba056c1b881b704a606940dd81e9004e245c46742998512244a14bc02b0062305a0dbc5d5000e23f40db86cd1e0d06de00381b70d9a014c2ad838306f23e847c2828d16160a4e14c829313ae0a54517429385260a5c4f2429993a20a644fa4b0b80a60e0c1bc828d000e1b341b88b0b122e07cc1ef4b0b93e61e3e4fa878f13ed23f600386cd06e2152c33988fd0ed50a6614c89ea961335cc65e8c5c960b17f480b4af99826343c65a805d15ef17747e848fd886e001c36685df0ce216d440441b78d9a177c23686710b6a06da2eac8fd0ba91ad61b8854b0d692abe017802b181123f621b80070d86177c7fe45d5800e17543e5813b00a6307c5f58d2d00562abc65f81230bba1fc419c841b1fa23ec402d8c5311fa336a557cbeb0d8617ac5578af70be6183c02e8cdb00f61eb47c28af095ef18d4361868e95e701341474af18d2a21dc6294ae98e221daa2eac0070276014c1c1837104a617545748c1f044e1b0c2f58aaf0056017457885f30a7e013463d813f00f6327c3d680bf200e143c3dd4af195e60174015807b15e21ec412f902105352bce0ab8159079a16840cd4af18d864192574c00706e20e0c12981e90d8618d4303838306f23c2a2eac13b000e2fac30385d4955f05740ad88a3082a2abc7fe8bea955f106c20a8ffd1a5904ee003838302b60dc40ae813b15d22bc455788a304a61f2a574cae915e304ec210841d17cd2ba609d842115d204ec20a8053000e2f145f98bd50d4a17d42e88f5b1f76221c30b841917c617a423683fb0a061d345fb4ae98276056c0ae88a3155f108453cc41917c525d68788cbd189504ee326813a91f7113c87147cb8bd21f2a427c50307f504ee029813b11f6306c35e884e91f7014c09d89750d7623ea4bac053027600ac2fc805d202e393c05d848d12b33e1461e493d8c7a32da47dc02b02b6057445188fb1a5217e4497d017124b12347c28c4a91f700ac2fc805d11f5245604c8008922316f433a484f82b6057442785f900ba228c60b803111f741cc7ea484f981218f602e863c8277213c09d86150c9a2fcc5f18bc50ab6152c5f3847d087e11642458b96913301a44554891810a21ee24c8ee2909f001c31a8bc502762f8c02986bb109e2f9c36185f91faa221434a85f90d1e036c307825f17ae01a40e6484f8d762b447c988870bf23f5209dcbc500a6001c1c1815b06e20574451825317aa08c42e88f5b1dde3eec5f988870c6a213c34d813a909f17a41f0815b02ba19c42368be70d7a2c1448e83f7004d1f2e236872a8f871f0c307860d19d51f0e6bb861119c51eee02e8410887718d4815422d87be065a0d7ccf319ee01662f4823880a706bc67d822d00a601642108bda80b3011467984230c9a33da029c1af19f608b40608029181e156c0ab854b00a6011402180410c9a33cc6598c6b19ee11f4568845910761e8c0da80fd00fe2a5a029c1af19f608b4060805900522f6c02e807b0876014c67740c18b9e174467980511965014e3d78fbb1f2600a43dd8d0b0f861f2c6798053009a31ac1368d070dce0bbc38d40538052055c65980c100a51f2e0148051009e32cc63581b5059e0b6c8278d068f873eec7c9802909c60fc4679805119661f0c0da47bb867222342fb87470c3510ee19c888d0f5e3eec21d8cf30b9e42ba21dc051009e32cc7fb8c6a80b308b401481af19f6001c0ac85c90bd217ac2f38cf31966341c3dd8bdb00a6109c3e584e307e220ec3da87a31fa633bc03d805b00b210ea060c0c103691f2e0ab8159042a43e408947bb9a0e32cc67983710a960dfc2ab804118d6143417e84e905b62812116c64d04591b860ad8157022118c60ad815d0b8641721d9c5e9085608e623683fe845b06bc67d8c0f000e0e0c0ad814f06e2057467b8631004e06940d385b30b82094c6598ccb006a17442fd86e10f76107430c8887110a22347dd86950672400c0da8239045a1f0c8078bdb1f7a3ec41d947c38a0a140c63582db1a0d1eee0d78cfb0d7233da370ccf7181e156c2a58cf308fa108c13a869b0ce118c667b81af19f6303c1f08cf30d7213465688f93110e17e42118fd4835f303c003855b02b6152c0ae81af0c62009c1f08cf30dc233dc23e8459082e25a421e8bdb00ba1eec36084d11a051eee60783e119e611642df85df07060dc41bc867112ee094c4bc81ff0f220f7c4ac46e1835e14fc2ea80068c6306bc29f80070bbe) (ReplayFast.packedGroup 6 0x3e48328bdb178a0e0c1b8825917de08dc57540338b4205640ab819b079a014c04f807517a22f140428bdb00aa0e0c1b8849917e6183c0508bcd05421b0c07c825917de202c11b890700650a865e28bdb07060dc40ac906504b22fbc11b8aad023a0504573835917bd02862d0800b02ae1b8485b850709c62f8c5fb80370bb2028441b87bf204203e48328bef046e117405140f98d361b0c150823717dd02865f183f107e6105453c844f17d61b1c25f409f817a2f6c1c1837917ae0a1c13287fe80671ef4019879d01f2027c0508227046e08c42278bef17aa17ac39547ff82ae05640cc85a10db32f9c319c48d13dd1756832889317dd13e60ad8157005a2abc36c8c00885f0564200c1cd04be036214dcf6713d9014e0ab81590332168402942398bd2011421782388133123446f40538132014c1b8815706f205640f8822c84eb122c69a4173983608c405d40dd98a6099466d409b82b605741f08045004d014e04d805307060de47c2828701ba302c5ff848d204d03761bc83831f0a0a1c2ad80dd06e209d4129809b0132014c003854b02e6100423e829b09f208c431944f999621ffc61e8605091a0214132910888030de41c1828702e6056c0ae8045004e10cc487896b04620d362468c3c82e7056c0ae84170536011429f80270b8205cc8778917121224cc1188e7e853732dc6258cd3046212341328aea853328d44d3809d13b105ce1b8837f082a107427b8cbf0a0614141188d5d18f60bf416d890c82770e0c1bc829881bb3e142df8371070609d412980070b62156c2a583e108fa19c434d809b00a60de414380dd0276245c88e817284eb026c04c8053000e156c1c1815b06f2152c0ae81a51146010c23e853f004e3e1414380dd0276245c832869b0d8205ce0b98cdb187e334c20e848d00c63baa0b9c60504ca312c20b827518a504ee498893508b2123462540dd98162ffc24682651269026e7c28cd718360264029838302b60dc41bc815d050e313c13288cf119a009c0218253017608c44e8409980a60e0c1bc815d02b2026c0b9829b1a9202641448cd701ba099c627849913dd026604d817317ce01741a68053183604ec04c815b02ba069c20080bb03e6344c2ea84f9004e0f84694841b15ed13e602e84f9009e106c69444f9846201ec7e887af0bba3eec69480e5109d1006029809b027607a404c429b800e18d4029813b0136026436086070d260e0c1bc890b000e014c09d809b01320e0c1b8829b03d2094a14dc6c10bbe447453b9004835b181480b417385360d340d681730802249422c8f36880306b414d834d02e6128c24f80530136113c09d8099000e0e0c0ad837102ba228c129911d12ce156c2a8854b0aae05740ac805d091612346628fc90462037403d825f09f10d360ad815d155e228c14b4173853605cc20f8053013606b42278007027602642ef83710a96405c2f985fd0c0a18046138c0b185e18d436081a70cda237c7f7417380a604ec04d8099035a11640b9834d0536107c0038a530d8225621a6c6bf00a505ce14d802b00a6026c0d6844f02760264003838302b60dc40ab815d1146094c88e834d02e61aac2548cc500ba405c2d18fd0869b05740ad88a3083e1004118834c880318ac57f429b835a113c029813b01360264003838302b60dc40ae8bc508b22f8c451825317aa44741188968835b001c029813b013602642ad815b0a96057414d8bc5035a2f54451847d17c6100488e86c1034a056c0ae86bf12ee3eb2200c417006e05740ac8bf30d56122c2fe8891095e2f2442a885301ba3e4c44a825f08020fba0d6c29b06e20e0c0d68253178a014c118891d12d32fcc24589dc923b0dc41c181ad04a62f140298231000e04ec04d80990bbe056c0ae86c10c0e447480283e10c5a0fdc48e80269283177c4a0429b883e0a6a4a0c6350d82181c35a866e8537014c04d813b01320a6c4a049678916309a4a0c05d02b605744a08c0911460a5c60b807b0f5e3e4c1f785a31e6e405a4a0c05d000e177c029838306e206b4017825300f61ebc3d687b11f26401c4238fed182e12bc61386c1223a29dc6058e0d1bc10a6e029813b01360264003855b07060dc42a5802b053606b41528253128211f488e89599f7a34d24a0c96705360dc41c181ad04a6276c1f08371070606b41298053013604ec04c815b02ba2504013890f0c56247635f891c92830dc41c181ad04a60fdc4ec429b80a6026c09d8099000e0e0c1b8829b04a60d3602e802b0bbe3ef403d8cc50f5a1b0488e900712b10a6e015805d202a01742ad809b0a9605740ad88a308fa259c015805302760264003896900f63ef43d787b10f7a408405181e9034a056c0ae88f30c6a1b04303911d0d2606ec0dc825f004e250414d834d12f123ce2ad83830aa20de42a5855702ba056414488f2895f1aac24584ae92d307a40ff8ccf1c1a3e14623496792ce1eb480387af00a608c4113809b000e04ec04c85df1f7a25a466286c1223a25668028a77196238344ac4a7787c2181c0ad815d034e009c1fb862c92d33ef47c982270056156c0ad85510a96155c0ae88a308fa447469a83ef0b46405c2468f851f91259e02e8fb681f733140ff8d1e8133156c0ad81570a96057460f8beb1a8200ac20f805d14ee2c2c1188cbf034a228c23e843f1a5a2a5c4b389690132))) (q (q (ReplayFast.packedGroup 6 0x1084418c831083e3502418c42108360ecc696464b987a32f466245f58c96310c67d8d030bea203e24c90168bff17fc77081cd04de310a3ffccdb19c643c466947f58b9a1b9c62e44f980f63ec427c47ed88da2032339c8fd1995142e238904489070dc42a586730ce2179c3b5446f82b605742df85c1004d111e306869288030104088425b923221da0f7c9d3013a280208bc03d01933fb441d87a32005001e00384468137012c237904480af0e0c1b8815702ba02cc05b804904a900ce281871a800f056c0ae80071846045c62b825b07c2012c02b848d0066026c064802712d6081c40740c980ae00cc06482071aa9032602b806d194601bc66f8033022e315c246841d210e080c68d409b80ae096c064807d0135032608b8c57091a2372019c49d000e308c019838306e2034a02bcbef083e045c62b848d00ae00cc661802f202e17e43028d5503de337a02bcbef083e00cc661802f19fe045c62b805700f61ec4423815d000e308c12d804b02ae0e0c1b882550172113c24680c8854b00fc0594277808e02e212dc49d0a96156c23d8d31022e315c0198cc3000e308c0509045044e00fc5f7842500ae091e2ee803d0fda400a08bcf8500e6337c08b8cff02b2091c13d80d8848f18140348f8500d62fbc20f81591aca122c71b80d8822f00cc0038c23093a0e0c1b8829101a70954050c55b02ae152c0ae80b70162012c23d4033800e308c24e855b02b6152c0ae804901a600cc66f800718460e0c1bc80a118ae123408b8cff050e409a08bc04902ae057412380b0814301ac5f780a10066337c3028055022e001c611815904b61eb434a840084b7015403d802d217231fa08bc7ff083a08046aa4033822e01bc03a8bef0066328a050c007184612742ad80490a960282019c1e50065045e0038c2302ba012424e854b0ab6056c069c8a3014311ec8224007812e045c62b8831000e034c66f400784b6120c5f7811718ae025c13b8d55014207ec00340a180e207fc050427789062fbc015805b00f61eb480386950f5e3e4c12d811718ae056c0ae85fb15a21ecc69888a300e242b4651425b89062fbc0158117029e330c12d8d550852174413b8cdf00b6423403d8e4f0fe909de08b8c57012e034e0ae815900e6001c13b80d284b7330c1528d3110620e0c04b837104b6142a418c4830fff107c5f7450b893a156c2a580970902055c2188298854b120c5f7802b084a0a947e58cff107607bc3da880119bd120e08b87ff18ad045e246811717de12742ad854b012e12041c1837102ae142c698848304b610cc406480f883a3552285c4591485045e24e855b0a96025c240838306e2055c08b8259101d045e41b8d1b106200ac0ad8157083e078c0f78fb1198635543d785d11f263eec0da8fcb1fa63fdc1678d311ad231fc027850b022d20de0f5883199be107c7d887ad200e3832407c48d090505fe2c8817e9017172c30c47ff80d63e123e3c7bd145a1e0453547bd8f0e1dfc518479d80e61cae14480d88dc333dc6a48ee119ad1b662458cf68c97108467d45d5883a314a25fc48d085d120e4d589dd013a290a22dcf61136910be2ad85510a96155c627848b1f910fce20e8ee68613055c0ac81968543055c0ac8198846b3d6c325829e8343107c7de40a1994600ce0a18d1a8013014c0048bc900e62f5c0388bd1006606840ff8bdf06162f145ed80a117de08dc1b8838304b20dfc1bc833113a906860298009179201cc050805517de2f145eb860517aa06cc3f58695085d02865ed80a103421aa45f941a18c6a00cc30380a10d36177c0298009179201c45e8807317ae006400d838306e2152c0d081ff04a619bc316841510e23fbc5fd41a18c6a181c2ef807317b643bc10581a1044e01c45e8807317ae2f7c43787f92042097c11a41a18036006431a800b06e2152c3378ae9038d0286019805300122f240398bd70c0a2f145ed8055034208c45ea81ff17be02845eb8bdb17e6099c18441a180a600245e4807317ae2f6c02a819b17e6028601980f9082a10dc050419b84ce449c77040f98bbe181c22d40a197ce00cc0298009179201c45e8807317ae2f145ed855b0a9621c43778bfb17e61824360883117c611f422c8a4a8067014c0048bc9178a00cc12f809e80672f240398bdb17d6084c5e4807317ae015430281cd0ff240840198bef0fee3eec7ad8bd50bd6002c0ab81590142089c072d0f9038d02865e4807317ae015430281cd0ff2408435d829e813f056406c4033846e1ac414f400980a6056404f807517a2075c050809f17b600cc1348bf30c1e097c5e2808500a6002c1c1837106fe00240f281e917d603942f883b30856442c85d82590a0a0be40e340e597c603e453c85d48013183c029807517a22f145ed80550016156c1c183710a960dfc1298bd5046200d40048bcd01ca2f7c10a90cd0d8e10dc5f1880912822fdc17b8bef09060b5c22e8aee81cb056c0ab81f302222fac271850514f2381c5f14009806a08c40d080e100121fac7ad80e517d607cc5ef40338c9a00ca07ccbe30d861b1c5f78beb14f2224a019c053013e00cc0ee807517a20564050cbe7091a08ac4e140338db21684029809f00ea2f445e2808500aa055c0ac819b079a00cc065906f108202845f985fd213a2ad2050c05300aa2f1404280cb0f8e203c04f8bdb0c1e) (ReplayFast.packedGroup 6 0x5742f48477080602e4281822704a221b4663805d0bf2173403d889b096517d6003815702ba169649e849784a202c2241c0070096012424b8483089e0fb47c98891051e32dc35e863c892f01240258097044e0fb47c98fbb10da053c65b43ed80ba0fb2241c157016d053e0a7805d0bf201ec80b87ad0672401c44685f508210306003815702ba01742fc826b00f61ebc19c8f931f76223424b85a50172030430c869b09051696227847108ee33dc7fd8cf2892f001c113825110da32ca135c15702ba09aa1a6c7a310d9027e4369009081d000e070809f092e000c04b8007029e055c0ae805d0bf2405c03d87af0f5a0ce47c98fbb200e223420885a50d1217d469a834d08ee21b411380b88beb161c2fc85cf096617d41f746898b0e17e404b814f0096012469a8cc50b9e3fb425985f5888620922d2c0070d4a122c878851d0096012449e451da08a0a3e23884771a51000e0d3800702b6055c0ae80010052000c018802f005a0d34352887b0a3a01cc01383e1127a31cc128828f017234e423885cd1c9a34a21a6c15702ba34d41a68cc48a3b055c0ae8c4b069a30f224bc09f01c2001c0ab815d01ca17d4135c029092d03960398f84813f0e0c1bc828901ca016c1358d03114e027c6214497806200bc6798cb3069b11dc12880b884eb002c7c2426b81ca016c1c183790512038404b814f04ea0d340058029009201ec662826b11e50d36003850b04ea156c2a8854b0aae05646a480cd01b23f2213ac5fb00b6001c0ab815d04ce1a9477088ab03361fe43fe85a50b9e089c41c83390d1201ec01480b908e211dc13a8d2881cb038403c800702ae05746658ce300ba1a9431e8cb10bd609440248213038e02e4177847119ce335c2e68e4c81c3001c029800b00aa0d3403980e1109e03946658c0b19c600ac7de807b19ae0ce444683b30ffd0396029834d00e60384003884f01ca01c424b8297005600b46078c050f86309c600889902861734609851d1855125e2fd805300aa002c003807b0f5a0ce434a888d1fc2125c13390170db219fc1d98fd519e5125e02980550bf601ec3d686950f660c048038071194e21c42088d77053f143c39c40e580a6015467d8c1f19b63564015891281c3193407280070c6a014c1a6807100e6125c070829f19b6327c43884471ac10a7e1a680e5092e0384003863520ca111c029834d00e201cc02a800b0f861fd4015807b0f5a401c14e86bd19ae326c4388d50853b324c83e8d0a81c3014c038807304be014c02a80e1183e336c015860514290386029805500f2055c41888371fc2332c6058c8f1c9e1af40158cb111ca26cc03d82130f5a1ec414e902118ce0a7c0708914906f014c02a815702b21fe43fe9021067201ec0158c0f032e1af41e682a29063306c66b802b12323f8224bc41f08423502072c0070c6a014c1a6807100e6015400586c31062214c24b825f106e014c02a834d00e601c434d85af01ca307c60587c30bf23f843738695185622142e6861881cb1a6c029834d00e6015403c855b02ae152c015807b0f5a1ec434a9021041e039423e843f146a269c04e829f19f63f8466540e5800e03944068661112b290442ac775147d0396029834d00e6002c03c800702ae056410988551472199407248558a560a82429c053069a01cc00c801b00f2001c2e385eb041d20c600386c30d3618343fac0070f8600ac3fa883119b6327c4388d608feb17cc210863d00f61eb419c9007111a187430c8fd50b9a1fd46478c9b115e32b23fad07d199234f46bd81430a063494177888a8f87307c6028c0b185e108443844f98d2a401c89144978b6e3f3400344939ece074c4f6434d800e0d3402980550016215421085f9112a01d4249802b00f6405c3d68339200e223427c8c43092e10bc62c83b312e9125e02a8075186e41f462f8c430bf2001c2f5801b0cf218d424b902b0fea12ca27cc05300ea001c2468499092e326c65386350c1e214a24bc055003241f424b84f903921f0c0038d291a92354431a887321aa353227cc1c90f86002c00383b31a6a18d442944978bf2173c7ea906b0ea6079435d8cee892717e42108007029e2ffc27c87af0f5a3e4c803840f0822124c24b848d18360ecc14b8f09182d13e660284f90286304a44ac42100a6002c0038895052e00ac6078bff181603341d98c1a912b01e402980770bf2108402a815900f61eb434a90070822143c44a88b5187d225621085f900a6015403d87ad200e1044287869506f20e0c143807900ee056444a8ccb116b22d465d48958bf2108480b848d000e3f9447e8cd70d86036a448c5cf07dd215602980550016001c67d8c1f18a600ac418807b0f5a1a5442a8c9f00ea336c302887690ab001c67d8c53183e014c00588311122356431a8079023601dc30788551127097c34c4855800e002c41888911ab2183c31a8055005601ec3d68fbf010a032c2468d4110a71b0c0e986928bb73fbc336434d80a60e0c1bc834d03a60a1a1a6c05300f2083c0ed8055155e001c427807b0f5a401c2ed85f9202e0d34325863d0bea393c3528c26869b01e400386350d261a6c361863d069a031a2edc05300f2083c0ed807500aa2abc003884f00f61eb480387af1f76006467d8cbf183e314c64f81231fa2224483e8d2d0bb635646b08eaf1ab9213e029800b106f)) (q (ReplayFast.packedGroup 6 0x311c2179068848f001c182802f000606bc3058415017e177c1b8837903d21ad40f983df048e074c135902f052509ae20a827d0905091e20a805308de19b413e847107d906be00380030fea001c182802f048e02fc07d8267035d091e20d841f19a60ecc66b41af800e0c1401780fb07060de4144864d035b056406c89ef093210ba07dc41b083e34d41d98d4881cb335c61f848f19c501661c183791ffd00be0018059005600b40178297219a3002017c007060a0164017803101ca0a3c65b40e5800e0c14063c15702ba125a02cc305000e016428580c700b20174182800301ca07a407d807b0f5a401c32581ad085e12fc65e8d48835b017403d87af1f26001c0ab815d202e20c42fe82270172113c23b8fed1a6903ee0ac8073207d03961c1837902b20a2406c80f9202e10bc25f868919ad031e02c80070006177c31a86c10c0e0394336866f089e11c423b822704a2031c003847708e2181c36086350d26097c0d681d301f506b6003847700ba01ec12387ad19a61a5437c40c780ba01e40638cb700f61ebc3d68f930d2a0fbc2d19017091a1a4c61e825f05061be465840e5800e016418280e481f7017403d87af1f76400c12385a3125e34a2072c15702ba02cc33580b080b3001c00187f500b2017403d87ad0d2a014c05f800301ca06b403a81af0b4617f46138ca71fa2050c07d41af8ab615442a58557202e06bc7e4848d086e35220d7c48b093210dc62740e580ba01ec3d6869500a601cc07281af09163b8421b8cd6835f017403d87ad200e014c03980f9082201c434a8ce30576329a07cc5fd0c0a338a02cc05d00f61eb434a8053017e000c00387f500b203e403980710dc21ffc803869500ba338c6538605224503e60298159035a124c2178a3680b3001c00187f500ba01ec3d68695017e0c14366805901f206b4305805d00f61eb480381e90c961ebc7dd81f315f23f4c4048b08835b19cc48b86f881f3014c1c1837902b21e72072c1ad202e17f467140bf8006001c05f80e501f2340a064c00702ae057405980b1089e089c1288cb30bba0322072c00701ca10b418281af0bfa17d2072c02b04d6303a05fc42d19ee001c18281af000610c46798031017e182414e853e817f1324001843119e600c40038305035e0e0c1bc8159017e03942068c4300e61cac00c801b000e177c1b8854b0c6a1b042e38fef0dce19b43378d07089e089c12885d9019232ca206c019003600c42168cf7000e0c140d7805d0006177c1b8854b091a01ec80b87af0b4617f47c983ef1a06113c31a86c10bb5039600180bf086233cc018842d19ee001c18281af00ba0e0c1bc863108de01ec3d68695200e22c466580e5188632f42468d03081a1b04349850f03161cea05fc003086233cc018842d000e0c140d78d0b0c0202fc68185f58db2405a05fc05d000e0c140d7842d19ee000c2188cf300620a7405f8d0b0c0218d43609017091a1a4c1418c42817f342c300815b02b2332c4388c93017e143c2088133108a0c048a38cba853b342c300805d00f6405c3d6848d200e310c038829c8993000c2188cf3006210b467b8007060a06bc02e85df0ab60e0c1b8854b00a6303c23e801b003201ec34f84590f5e1eb46818f930d2a18d4303911d07de171c12985d903fe07a46838cef19961b9c4248d0a885b000c21b800700060c1402c8cf3006206bc02e838306f20564216844f00f61ebc3d68f93200e03e47f68d03196632f40f4872b188510b600380030d9a132202cc42d00b106be20a841b083e06ba182c00b00a6012c1828cf30836002c0298047060a31ac003800300ba051467781f30fea332c681813b114e310a182c0290006001c3d183050bea20940f98837028a002c02980470052320c4078c32906f347c623880f8bfa203a418c7af0f5a3eec803840f0b4617f48018cc4904b002c06080528fff122c58244c98b421322182c0030f46182c18280068f471e8c00380030fea002c029804b19a6106c0148ce3027617f44078c3e8f47001c00185f504ea1e8c3fac6c11d651f0e30288bc8f470724014800b02761a2462786ef18b11a2602d81c900f61eb434a90071c1a1b8213ac00b00a610dc13a45f58016014c0258415090709d41f6c41b083e34a213ac6cd08e2130a0dbc5df06e20dfc373871b0e6e0d5c17a40e1820603fc4d040038006108400180e1000e105413e841b1a59000e070800319f60fb46968031036e336c241860500b601ec13a8af10f59120e00181b719b6016c07083ed1a5a00c403c8007090601ec65f87af0bd609440e38f9304260bb41778c7b04da35722d2c1a50092009a0dbc00301c2001c0ab815d036e32fc28ec251009202c20dbc05d07da34b4241804718f6177402e8031000e056403d81450f5e1eb468b8f931f76401c1f8826d036a138c6ae82cf0bce1c6c3738d6120fa06da241c3ed1a5a1774018815702ba01ec12387af044e3e4c80c80b887db001c1a6c04b051f11dc822414f820606d2060c159207d000e070800702ae057400186350182053c0148031005e00b414786bd069a11dc2d2434d82ae057405c8251196e31942f4850508050a3e28e8006829f01e4003815702ba120c0a780b30a1602c4147822704a220ec1a680c6851f113c448828e829f120c1f686bd012e3e4c7dd8689029e17d2344c00702ae) (q (ReplayFast.packedGroup 6 0x7161d182ab038a120e10d825488e70abc36b44718d161a342e3446f808e330213bc2af04ed06be1e081ae80b3107402c44478bf6202a131c39704c508a61c8822888631074726442d8bf212ca206c4191ca90a3e2f6828e84d70aac13540998b9a02621f6c49d097d05ee2c5817a870f15ec43c430787260c1a1bcc07122690c7e02d886882ab03bc18f406180c2432a073c15501cd0a761cb829c82cf0e640b3434d80d21be2136c03b04d9022e28f808a8637019c83e41178bd6045a063c5ed018d0c661d087a6860b15fc41142bb80a232e214ec56d1b9d0a6e2b6882f1b9d075e0eb806b041d0a5e2b380ff07320592149c1d120bd0a3e1fd857d10d509de0e9820d04161b04035828a84eb09ac2e38759058a3daa135c1d50d1a3e0a123cf9102f906de2c5811f02f906be1588f7507bd062e1e2818a835b110c2b2854082cf15bc0b3417380e6413209dc66b0b1d045e0248251038d03ee23384730ab903e618d83630631037602d8fe0818f013c72b40c380da3f3a060c11f02422b0204dc15b02ba169204cc5f70e86186a02cc0691c9900e60fb82f8805f11b433640098bba045a001c64d00b2000c01c8099000e002413e8a7917c6173c2fc8bdb005e2f9c2598887110a401c04d8fbb1f26173c014804700920fc45e6814f17a9026e0018009000e026c02a840f091a2f2403980c7041d026e061848d01822f2202cc03901360162061c15b02ba25ac4b68026813700e404c864d01360de4037838300d60a1c2a8855b00da001c2a585570186313c61f8c37083a1bbc4388fc918be18d4064c60d0d31030e01c80990c9a026c1bc806f070601ac143806d00aa056414d8007083210746948cd7193617a4807827d03463f942828c1b0fee412c63b409b80d633dc621841d1fd50266326802f00062fac67d803907060de46a0805900de01ac06485d5050e03743194059a1fe014a01cc02f02b6057420a8039013610cc21c80c300b233ec6a080c901f2336c0d380271f0a026462940f9819203343f740c980de01ac66d80cd18a5030e005803f00a5016602c800702ae057424b80c280b3030c20a80070706055c2a883790aae057405880b3044e113c32c80c900b201bc035806d035a0a1c223852300be174408b8d2919a60334625405982ae0574059844f0162089c0ad853f00b2009c07d85cf022e03e405d40fb9a5203e635e88e880b33e1402c40e580d21f0a064ccb319e600f40644059834e016446e84bf085e03946a4809f80d2229a04dc02f0006001c0048beb01360d3421f409b8bf2000c0048bdb082a10ac5f185cf000e11c40ab850b016e01241138bd5045a3eec44390fa807310540178003000e00e404f800917b62fac5eb806901f2026c3618be311662fca07cc003013e00bc0048007087e012c07d409f813e030e03e8052813f027c0034039800e00e40378053013f00fc07d40398d3610540178003000e055c0048beb0bf200e404d847101f62f8c05b80491faa089c5ea88871f7608b201ccbeb0bf2069c20a800702b6055c0ae843f17ce0f842f4804b08ee009c20180b900aa01cc282822704a22f245e68bd5091a00e404f402f805e18ac001802f087a10c45f18bdb086e105400385df01f22f5c0d786350c0e030c0ff8bd5007a04ec3f58833045a23ec7f6413b8c0a01a434a90390399030e30380070c6a000c21e843117c610dc5f38009082a055c0ae813b0a3a030a09dc0090bbe082c0d282510092071c337813b0e2103e6001802f087a10c45f1843717ce2f6c0048415000e177c0ab815d034e182c0f481f317be03e406186e702e62fcc355848b12fa171c1238715036e195432b8276848f149c283808b179a05045e841738dce18d4815813b97be2f6c1b8837907be1afc1e8895c81872f7c5ea803d0bba0e1c2ad815b06e215441bf855705ee2fdc7e987f11f860fc413684e301862f3207cc1f3087a000c5fd843717ce2f7c5ed837106f20f7c35f874907a22e42017c00306e20de41bf802f01f2182c0f486b5101207d40f982f717b62fdc5ea8bdf07be0b5c1e88b3d0eee2d0207cc0070fea00bc00385df00060e0c1bc828901f204ec0058055048e01ac48b826b02e60e0c1b889d10402094a0b9c20113de27d44f684a50c9a05ca135c0070276002c00185df005e03e402a82470a1609f403581ad835a156c2a8854b0aae338c69a8d491dee3f220d6c91707060de414481ac848f000c003815702ba00245f98bd704fa3b845f181af0fee11c47dd80b9044e09445ea822d807a1774801413b8006001c2ef802f01f2014c13e813b007e09d40d7413b800e014c13e802f0bbe000c237853f0d6a19b4238813a81f30e0c1bc828917b6332c07c822d00a600fc29f862c845b01a4681815900d601b462185ff1926126413787fd213e2ad2017c0070d821b34001802f00a609f409d80fb007e08b209dc13b048e33dc6818ccb19e6310c0348417114d091e02990ff035d08b65ed837106f22f9c5f98be30916105c0f98bdf07be0f445b8402f800e002c07d802e835f2f9c5f98be317ae105c37740fb82ae057405880bf8cca02ca017c00300120de41b8815702b208241164003800e0e0c0ad837106f20dfc0ae8003060a02fc01781af034e1fd407d82470d9a0fb41f090cd004e01cc14681ad03d207cc13482f507be) (ReplayFast.packedGroup 6 0x1ff44218bd70a1e10cc84283ff1652353c25d853297df347411c8d1497d7421467440e584ce03925f3d0070d2a3f9465e8ce497c734bc20d8bec8d2f173c2e68d3a845b1814030869704592f7e8408fe497b7173c20c906a919f181c307820e8f8b019c3e248538b220eec29d86870fd2213a3f8c37d119d1f0607f827f1011168e062885283c304747f8834110d9028e01a823101461efc3e085a30fe207823dfc06101461efc3fc40cb810a09bc0654bd78c0a40ca16dc2db1d1122d600b88b48fff0e743ff4bd582c62f46428859a979b0e843b4455f8abe160486e8818979315d40ba47a78f4e43440be4bc5860e43440db4bbb8742176a138c0c504e105961c9816487e7018c1f944ff871e13fa0bcc3b502f12e5e1c98d6e924b0b2c4924b8f8706000c321837104b104060348100867f01c419f429b872e0a6a5c6c36b066913fe1cb84fe962b178c58a4b8980ea416a5b8c015001602c217ec47705f92d861ba836b05ed2cf600e800f01692c3e0d28b0e95fb15fc3b744ff87322bf2162c2c509fd123e0ac848e962b012c8854b0f83520952586c5eb0ce92c2e32180029613178c8854b05837e013c17d4aff8e4a1cb45c446e18e4a2a2a161c2c30dc124462d7891095f3196c33084028dc30e0416286e09183069457c449b8b56126a27fc70d11810b4627f82d095f3069c10540079e4a001a252c5e907f50bf62f484a485d30dd41b582fc821b04340be42e185d20b8257bc5ed0e2914767bd851d071116de2db85ab0e29191e015864695e30be4373854b90d2152a577c349141d127600a849c95d7170c2d8871a95d315e4232876a862f0c5c15f8975103524c6498831695cf047c43681b68e571bfc395431d87120c741434ab582ae2ad239dc11f0e7523ce1cf88f2956b15fc2fa481d876a2072557c5ef0e2d2ab61ac835b05992a5e2f581c68ce706ec33948e5801a239253cc00d0016035223dcf6f08f6157253bc5791f29142e1d4850a946f01d47d24601876e1802516c04b20a5285626d855c93df22cc87f49ed8e62148a4e8c043200125f6081881892ef1964392881d8fca207418b497584320e443db47638cca124a18bc2bf06820c5a1cac3950ec525b62db909692d7205416f496986820b7a4b3c00d1c91257645b85d292b30eac1c44941837a095a49ec5ed0e351be631486f8926b094c31a85eb0cd91cae1c9872a8c5f17b4317472b8e5622f2499c0910899035e00e801701ad24c640d87d7060d24be15381d1078a3e0a492c4df0de5247600e800f0165246600e80b28c031624300413b875604ea48bc1a5034e0832395c1050e5502b60dd80ad04ad2456159839d11f5244e3308766870f0f841f188af070d243e00f80110161242e25c84b2920f15e43b548fd87421daa47dc3bf11e70d641ef48e98dfe0b7a472c00b01ad19fe1e3867e90d71b9c44587368c670ef42c882ad078207441ac886b0fd222fc1ef836d06de0ccc319828890d70d6415683bd0b2205fc0be80bd0236201e0c5837d052509fe43587d8811f09fc047425d83a2097440381810315233e19582868adf15bc18348bd872615a408281648fc30ac43f0472b9f120b7a0b3c56f07321cac0b348b9803e0044059403980720bf245ac00b022122ce00a800b016922c61e08f8e915f008400980b0914f16441de817c82ff0ef40bf461f8d2a105430f489997f21d7c5f8487b8442029c81a48799e3a3ba411d8e168cdf17ac33746d983aa0a2a300c72d0ee504b60968127004d131e2638e290ea238ca263c7450e86388a047c08f098d15f636c8600821715f41d2810a90db1f94435c7d1029121a617a85ef05f106160c285088c0318045c746d98ef61b62247c2c1091d214e10c8270909f22fc3b9483d841a08540378fa690770f7c1e181988aa3154411e48398096418a41bc597031920c62b480ff09e520be3ec88258fa2051a33fc59702620632138c67f04e1208e30887368e571f7c39545578bce178436a424b814a092c2ab8026901f1334123c58b048d073e10d82a704a905360e7814c901315a4404480b8ad20e3c404c0ff02c91ad61d182b306b60f7c0dc835b05660e8c1ba837707861ad23ffc2d307bd1fbe07f88188fd70f0415483de8f8716e42df868e8f5f004c01281108e771cec3f247a787323da23d1c72d024236c23cec2c106611cee3e8814a8e5722e43b140bf817e094a37cc6230b8d1b86270855c8db31dd45c646cd80da04e235ac2f51cf63dc234fc4150c350d4e03783528d27010417d468983b20cca0e2c65f038919ce0548252862f047418b46598b223fc207cc1210e5a03e2326c37d05f9192e1d385da8c671c8433c87728c6306e415a82568c031e045dd45ff8cc60b722facf6f1fdd176e330858e8bab0dd417a421f8eb6087c1c4450b815e142a2d2c4211e59149e06885268217042c41e4557841a01bc10a455190061f6a2a5c71505f11506083810b004d14fe090814889930df41b783830991149e06780268a3b0b0c01343b987463dac7bd82c50b8d09c629d83b904e1142e2be81748143152c2ad80a1090113267bd8eb1071112fe31586d6896718ac36f4179824a05e2252c04b0805127600e813888f71bb42e343f587ea11ea24bc08f04490b86170838889270ea40578258891f0f1c1c4447388e211ca139c2c104e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f45ae8c908cfb0c344388b5f0dde19f4654430f870a0dec14486911922339418785150dde19f45b3469190920c343fe88430d2232a4377826719291bbe590872316391a4618685150f8a2d9c0a0867b219a3212273c38506f60a241c0833119e2334464b8d21062a1454273445d87020dec198837308720f7c21b8be10836344221bc30d0eae1d245ac877b16dd08e60d2838106f60cc400082130bca030c3ad8759112e171c109854f0aaa148c1c0837b066210dc11c843908ba14b65fe841b1a7d117622e830d062a325a21ccbd90836335221bc38106f60cc41b98415086e18ac1a683df087233346488ced07a20c3c4a544398a9e15542918439061a11764a7872312a910e66868caf1aa60c2c35f8950869b334464b88711a4d08e62a785550a460e041bd8331129a25bc3968d2719da0c2c65740c38eb2182439b400183ce07e40fe800101860d3422e841500860dcc1c0852d0be2225c07190850a0a0be40e3852d0a0a421420a838506e6107411c86910dde2fbc68a864308711bbe3a88c89028232aa348c60d0d2233c4636814119291a462fc8efb0d2233446908bfb1dc11a463488c91028231a2348c06910de32547708ca88a5b0e041bd83310832326466a8d11061614b467a8cd5070a1d641bd8f7d051234dc1338b208a5b1d643ab87510e6e34ec2d587150282141c63a445d869a030c000841503fa079c2a785550bf2148c348845d0dde105420c8c9919aa344406f830b0a2a1d2c2d087fb028214b442b8c750e5e141c3718d3a8ddf106469f46918a9e1554291804306e60e042f880e307fe4214271850505f2071c28586911a4e32bc0a08c8a8d230dcc1c082f906f60cc43488cd1192e31c418a8515166603f454546918bf21a446488c6919d20c3c28a82d916651a463a5830d0d2232ac63185cd05b21b8c4528cba8d231d2c06f87fb10ae1454186875702822dac599872f0dee3222273c2671639117620e84191a5510e63cd82588473172c2e686971a9e08e46b540c38002030c10081f919fa07f468c83d10402079c66e81fd1a323284185837b070a07e40218001082a0e041989133050e33f462a826506e60f7c58c434d8002030e20a89d08003000410086ef0d2a07f468c81e719ba07e467e80c31942401c0348605069a32ec5eb8ee100c2097c18084390a1e42646ad40c38eb60194781830b1dc217cc0e588931ab5000637790070d2a07f40fc81e706f60e0441980010662030c22e8c9709ce2c6c65744e780d20d345eb8ee104be143c84c8ca888bb17ec3ad80651e06420c0e68ee11a42349c12f80c88187079c1c0837b03fa000419881f90dde20cc80380430eb232442fc8067063610442078ced0a1e1cfc3068be719ca3104245806b1c763362000c5f903ce07e40fe86ef10661a5400080c31fca07343d9825f0872401c34a8ee10f660c040e6825f1fca15643ac854f0a92155422e873f0c1a227c7e4445d8a1e104221cc30103fa10e444f8c4888731bbc34a8849113e3182061c00103ce07e40fe86ef1066401c1bd83810822143c21c845d0666030a22ec75b070a0dec3068bff0d3110e65f38fdf1881030e0f380c318d207f40fc86ef10661a444438f93008612744e884330872335466c803b15a2139c4488c0d19c2113c12880b4800301a40f381fd17d600040fc86ef10661a444438f93070a0dec60082890c1a225c66a88910c1a225c66a8063188201b43ad8759034a060481f80d50d1e3034010847108ba17ac6704c0180c63ee46204beb83ce07f45f5806900c631025f5c38106f62faa5fdc06919a12fae19987f290671a546668cf11066343458dc30d197520ce34a8cf101be325434a851f069a32ec12f83012132341404f833f18891bbe0fe81f903ce08043ab8833110a1bbc67e8ccd19e217ec5ba8d090bde2c6c686908519ea3e742e784e307e2141c01d8c6c963717ec5ba8d090e96186c2e7908519e91bbe44281fd03f2079c100804306f60e043488d1919ba01a4377872110e20c34424833319423ea43fe884317ae143c09b818118aa12346a1843920011bbe10081e703f207f4442869119ba181403481a51ac62fac0e687fd10862f5c28786ef0c1a2fec60046ef99ba34641c2837b07020a246ad809f0dde31546a180d903020cc4650830b08722c6a600c75b0eb20dec1c0873f0b8e0cc468c838506e60dec1ef83d112562ffe7ef828697f708040f381f903fa22143488cdd0c0a01a45f581cd0ffa210c5eb850f1ac61d645fbc5ab0e692fae1008d6303ce33743ad825f04ce03246ad48978eb61d640d283e10be2171a3b0cd6721e234ca350c89716ea35aa348c0430eb62fac5fb85f90d22097c3508bff19aa2fec7ea860d0ec12ffe3ac8069069a1ff44218bd70a1e416435d88ad062234fa350c5f920b23442348c5f90d2234445ff8fd48d231d6c600860d0d421a42600cc0120b234fa600c74b0c3a2ffe34d80da97f73354676874b17b52fde021875b0eb206941f085f10b8e17cc3068bf719a233b444b874b19c2187411c86bd19b12fde0348bf71a4e421404c8d2297ef225c5ba8433210a0ffc6b58d7d08da22b435e8d4e97d70e141bd82890bf22fac6908b751aea2fcc8428d3697e71d4c5ed4beb8bf23f9c35290f10c3217242e68beb0ea634425f5c6a517d601a437782671dc2) (ReplayFast.packedGroup 6 0x20e3a4875716da1ddc5b74059847200041bd838103f6016431186090c4a0ccc041837306f60f7c07281010efa2d7a080c757068e2dcc3c48b7681cb1d5c5d387771745020e04180e307020dec199837307be433428182f901ca1d2421b8ccd18d233a41e882d9167d03966868c8b1afa0f4416c874f167d020e1c0837b06660dcc21c852d07be10da02cc1a50bca07ec073823901861d6c3ac88970b8e020c20d810101ca0e041bd833300b218ac4b887251299016602c87570e4a26643bb899280b30e041bd805881cb0e141bd8d0d19da05c431587c3051235e413380e50cf624da0b8c75702e104063ac810083433d7c5eb40838eb2020c0808d3e8107020c66a40e7807208e40618001034a2fb40fd85e501ce2f64302806917ba0e141bd83810c461824303833317fa0a245fa8849061a099c3fe8b1f0dde210c287867b0825039e3ad87590b8e039c5fe81018a3e1cd2073cbd901070dec1c08721061a0166199874912a900e611c80c3000200e402c8bd917ca00045f985cf083201a44548bfd0bf6068c5df811b110e22144468f930d2a401c0e687b308223fa412f83010606143c2c3909917ea027c24886831796403403888a10a5e134c5e38083006e1e7c1f883ef0aca06b441380e704da1b9202cc0390002185410982390186016402e8421020200c48398bda8203108402e85f919aa068469f827b0202187213dc42100ba17e44428695200e07343d9841104be0c0428790991a6e027c3f38c4c834321d480e85fb115a040684d869b0a9e34ca02cc753047100e601c842100ba17c40008615042608e406187590eae0164080827b19d2140c38e82f3034109ee44b860d19da1d2c2f985f100a215642a485cd16ea1b8c44388852082401c207845d0806038c2158cd9091a310413d80711142036c362848088bb138c282870705b231a2080c05d0be233940808ce90b9a10c466c842b01c614140d0c14518d104063ac87570d21016601c88970be208e406187590eae0164306851f0d22225c2f98101034213e219fc02b005a300a0d0c421013e06845ba8885067e051461a41a1828a3222080c421112e17cc2f8805101d2141420180e3085606846a58d4f013e17343a88c5100e204020d0c42108ba22145ba8d750d4606842238c2d08ee35aa22ec695200e32ec4478e0d0602122c09c807118b5016601c842100ba225c2f980010c2a084c11c80c30c2601641248d7d16ea221434a9007039a104412f850f1fc6354c706833f18c109262f887590eae140c38e82f3028a322a02cc42100ba22a445685cb0b9a1a6c2a780db1ad60a9c579845c807317c40008615042608e43ac875717b21a44034889700020dcc1c08bf90b9a1d4402c80e309c614145e7803905b20aec15a824917e219f45fe88490dc6229233ec7570c1a2fd433e875f169d01660348415085622a45f48bfd00b218345fa469d8d2a401c65d81cd1cea104227cc145190911760a28c80869b1d5c3a184f8847308e46888897069a346430486071a4e1dc4690434d8472344444b85f300022f84668805b018618542108213069a117468a869d110a223434a900706720734706825f189201c44508fb718291a7644b85f30eae18642e684f99a46140c2db445d88421d6c3ab845d088e347412486d10cdd1176210805b110a1a5480381cd0822097c2878fe31a42027c19f8c48847333440008239042634642e7800117c2106c302803100b641fc1a6c69b0a9e1ab468e423980022f8420d8cd1070a0dec0d281fb0bca33c411c86230c4a181c1448d2104ce039433d8b28847333c4668875b070a1d641bd85c704720a24690826701ca24b433d862b126d08e63ab87c30c5605c64b9877512e1030e000837b07020cc406181fb02e22f846688d19192e17ec1a68d270842117468884f90eb23f5434d854f1efa08e468e44f98bf6016c27c445d80022f840fd8d19084217ec02d845d09f313e4442445d912e1834690805100022f840fd8d1908421d643ab869d1a4611740dc8aae8d3b17ec2e680590c32345434e83b31a39117615d83730eae0e04579850315e10d3606181fb02e234640008be108421c841a642398d3a34820b8c0c303f605c411c845d09cd1a46281871488bb05c43b88171018608e422e86f70d22016c4568429028632a43658c9c8def153c37b85cb0286329237bc42108ba016c45446918e9617dc34d854f0d22338464885cb0842186c442900706351a4634d854f0e9617dc02d88490d2a22140a18ca50842426a2a7c75b0eae153a11cc1fb00022f645e9823910e119f63ad87570d361a745f8854f849219ba273c143194105c61c0837b066200040b8875909ce1cdc5fe44e782861d6439b8cae82e300040b88bd908bb050c6484171800205c43068bfd028632ba0b8c00102e2030c0fd838106f60cc4309845d06162f4c6508739084216ac2f987590eae143c208883f10863e4c4468b7519561c5428184e31932173c364445d8be607ec3d987fd10861ce428780010822105411c842119422f8c0a0830f81c6141463e4239882a00045f68bd3083205045f28bcf0a0a038a061c38106f60cc400083850a9e1d5c2aa8213018608e42f986230c4a181c1448523061e349c6768d0d195e35e4185826716421dd4591430f82e20e141bd828907020cc4273830f08ba)) (q (ReplayFast.packedGroup 6 0x1834803833919da0c6c03d8c91005a31a4176850520ad02663ad86988107032c0008083007207dc5ee8099110a1a547f28bcb19760c040668bfd21061fcc5e940cd819a0c0419482ff17a503363ac8f7d1dca2fd204cc0010072020c0658099013e1d345fc40c38eb61d5c34d86bd0d622fa40178bf08133020c000809917ca17c401c81f717ba032c2fd875b0eae030c84d861d17e21a6c35e866d08da2fa2061c083000202645f2803903ee2f7406585fb082a030c30b85cd013e2fe2061c6bd0d622fa43f68bf08133000404180cb01322fe43a68bda8133027c01c40838072027c06580830d2a2214210803903ee03340cd81710ffa0ce402d8fb70bf61d6c3ab86970c321a6c0618099185a068c6b540c38196020c34a8885084217ec30c869b00b600e40fb80cd033622ac0b887fd06723edc4218bd70a1e030c0d687390c1a0d5c3b08117185106b63ad8757010e30c40d1c2510cdd030e3ad868f018635e20cdc421013e068a066c0cb0842020c34a8885007207dc066819b03474354684419b8072032c04187fd06721a544428421019a210c5eb850f00b63edc0b880cb007207dc0cd81a3112e032c01c81ff06ae06e40e587390b9a1d0c309842d010e1f2c6a941a381ba068c21685cd185a045c6b541a39a8e045c60e419b819600e40fb906b0c3a173435e81cb01ba353a073c5cf084e1b22041c0cb0842020a06ec2bb00a20e141b980e6810700e43ac87570336032c04181cd035a016c01c81f70196020c0d1888d06723edc4428ee11fca037412f8c4d1832022411c9083193201c429742399a6e1d6c0648d3e835b032c04181cd111a0ce40d641fb8fbe058a0e6c6970bf618643be861a8347016c67a809f1a12068684990d4813f1d643ab819a8107032c01c81f70106027c86a8d09019b17c43ac875705de140c38e409f912e17ec02d87b306022214446900706720334682860d1a1a3fa48418c95013e31142468fb119f21b4c60840cd863e311444290070bf6016c3d9830101ba097c44f8c9502421eea041c05b019617ec01c81ff1dc203340418d4b0d7a068417782ed1aea32142e6802d0c32226c40041a180b63b847f28c5b0bf61ecc18081a31af207347db8c29022e359c2238885200e2f5c0908ca900e206820e6c7ad200e0a7c5eb41a3912e1c8430941a180b6045c0448d671146111c074888d190a0ce48864083819a032c7f2889701ba097c2fd805b0f6600e43ac87570c1a068c7db8083034205c404c81cb039a045c5578c2c839b1d643ab8aaf1ad5072e2f8875b0eae0bbc0dc8d6b185a11dc33a41a1819600e42fd805b0f663f9406688970c1a037412f81a30106221480381a08107016c7db830118c2354c61886bd00f600b464582ed022e021c2238885200e2f5c2878121010632ba0d1c5fb0eb21d5c3d68339200e22345eb80db0d36187430c87270b9a35f40cdc2ef155d033644b80cb0bf6016c77080cd110a223419c8fb70336183480387b317ae1b4c3968c3083371b4c61440cd80b63b8444b8051019600e40ff8171019a18341d98d66819b05c42f8875b0eae066c06680870d8600ba0cdc613112d05c63588446819b225c06e825f0c26036c34d87470c39032e01c81ff03ee000467e8bed19ba05c406681a30196225c2f9860d1ac621c4650819b0ffa21dc0e58c548337016c0cd40cb834605c401c81ff00022fb466e805b03ee33f43ad838506f634bc01880cb050e315434c85f304b5032e01c81ff00022fb40d1817119ba016c06581cb0ffa0ce47db8e4b1841072e02d81cb1ac6180c3d983010fe5032e0d18171007207fc0008bed19ba016c65080cb18423edc3d686950396433c6b141cb8eb61d643068f7d0d320c040e540cb807207fc65081a3019a33740008bed039a032c65041cb84be072a0e6c1ff0eb21d5c1ac835b1efa2abc08b8d631abe355c3a0875f062a2dba0d1c0cd02e200e40ff800117da337402d81f719fa356c77087fd0672068c69781ad806220020d1ccdd00b633f46ad8ee10ffa066e19c8fb70da63082066c171007207fc0008bed19ba016c0fb8cfd1a8603346ad8ee10d561ff40cd8339044e01ec018802d1a5e31f417682ba819b00e40fb81ff1a8605c466e80cd03fe00040d688970186068c6b141ad83fe18140008bed00b606942dc860d1ac621c465081a300a206b4400869d0f5906b6038802b005a30848288c7c834718145f6805b1a5e00c440087ad0d2a401c3d981a18e5a2f5a066ccdd19fa033462a4171807207fc0008be3082a00e40ff800117da33740fb8cfd070a0dcc2f8889701c620342f9844f02e2107c6a185050f361fb4610833f1aae096411b87bf057631541ab87f282e300e40ff8ca1082a038c0ff800117da141409f8c7c81cf1b4c1d98258819704fc63e85a12155027e8038bd70a1e422a041c07101d209e202cc4e320ad00e602c8039013e225c66e800117c6020c061c7590e6a1cdc28783010341027e073803900b2337402d80c30be616e42d580830c1a356c28f873906021ecc3fc906f013e30840658c55030204067ee837881cb000403d841517c6051418740cb80b61264065409f9ab600040728c55013e105420f8be30f36350a072c049034a01c40448027025a3f72041c03900b23374000821304720dec1c083331ac60c3404182b9086d) (ReplayFast.packedGroup 6 0x9416c8f6f0af21ebc47c8f61070e261a16cc5430ad6190c4bc88f91242098c4bf40258346008400980b30f860adc3318f8b0ad6150c2cc87c30b7e00942e180210eae0e847b7857906361b14331883b044a0b6218dc3a10eae068c2cc87c300262f341f582b7209220ec177831a87d716642df8021044a0e241f5883b05ca2baa0f1c77f03c5102e1ba854a861f068c18741e38b320ecc0f180cc87d70ae43e143e59e5a106479341cd8736073206ec0dd07671e1c3bf896081bb16fc2dc869901ba1f0c361856b0af20e845e687e106b62baa12ecbd10539068e3e181a30d86037416e825c83471f0c0d180dc870f03fc6fc434d800209520b8c2a902e10c562b18314867f0e3c3e0431f884237120a6c80901fe053218dc3ab04f2198c53b8aea862b166c4288b96861f236c25088de861b03f40a44303876a25da17cc3d507110bae21e862c85b32ab41c4429f8baa0f7a0f1c2b9060a0b7433183ad0afe078c0ba8af30b720a7c3f083df077e4444315883c853f0c141d6857f03c605d42d885c305d509ee33082dc84f30eac331876884db0eac222425d82760e1a0d1c57b0345096e45e846909dd09262bc82398cc615aa0fbc6630905078e0098021177617fc05a41db875a05d20e6c3551dd9072e3ab81570afe3dba0e1c2c106aa0efc19841c181fe2f520d6c77b0f0226620d1c3e307c2204a072c5730eae0f8c1f280e483370aa47c540e582b203920b8c3c12021039e119822c81cb16542ae40dd8efe03363bc8998819715c458840c3874606e43268f70813f1f6442f84ec813316ac2da86708117174430c407b808a2202033c57311f9018e246848b18b50176307869880b31dd44bf403980c612347f4402f899a3bd440c4005883a10845f4400180f600e40f48001005e2fb42fc81e317ba01745f285cf225e06943ac875b000a000401c802f03d22fb403d805917a6019c04585c7004a008403a84fd02722f2c0e88cbd01322fd2045c1d503b2183c5fa8cbd0fce2f2a033c5f90eb61d64287841100c62f2c03385c703b21fca033c02109f90166002807b007207a4000802f17da17e40f18bdd03ca2f843ad875906e60dec0d2806706363fa42088bfd0a1e184439f85c707be07441e8809912561a1c5fa4005807207a4000802f17da01745f285cf00f617e40f18bdd03ca2f843ac837306f61d5c2d585eb0bde070c0e08bf117f21a843588751110e3e4c1368bcf00b21044287800517a60c6c5fe873f07be07441e8889901321b5c5c940059f2609b45e79041019a03a45fe81150dc6138c38183eb07e21914002900c80b317e40338fb300b22f4a02ec07b007207a4000802f17da17e40f18bdd03ca2f843ad875907c217c444b80c3205607540ec861117ea2ff43a5861d110a401c65e831b17962f4c02e8be909163794205405d807207940f18373070210ac02e407b807207a4000802f17da07940f183730702105420c841d17ca2fa402ec07b01c500be01c81e503c607a40008373070200bc02e8415083e2f8c0718d4300f7140c28282f901b9017601c81e303d200bc67e805d0eb61d6403d83e10be240ac6ad809f1082211442387b5011600ac0168c2118fa1b4c2828d431472113c257409f805e00e40f4807b112e18446b1875b0eb20f842f8902b1ab607640ea85f30f7632f418d850f18aa1f9c650407b8072078c0f4802f19fa079468c805d1a5e00c404587ad0f62401c810807b1ab617f465e840f18aa122c6a18d1909ce0dcc1bd81810b420f7c0ce408b807207a40f280e51a3101ee3ad860f0d321a3c12f90d6805f00e40f1875b0eb217e4210808b07c217c444b902b0c22027c03d8b75005e1d2c1248d7c805f1d6c3ab909b0c3a1a6c06580e71fce352c0178d6681cf1d6c3ab8d01005e33e2065c6bd0d46341203dc09f0072022c44b861103b607640ea875b0eb217c41f0902b084217e444290070f76143c446833900f610842fc805d110a401c20787bb0a1e122c246814318b61f9c654407b80ba01ec015802d01ce046c09c80cb01d21b4c63c40e781ce30c418d8c0681cf039c18d86d31aa5039e3698c9c8197300c7e78c06813f00e404588970c221d6c3ac85f107c240ac02884210bf201740f281e319e2348469386a5069a18744429007081e122c68a86d3076630543238d1c811710842fc805d007207940f1808b19e24244688408b819610842fc805d007205c4018808b178605140a18cab01ce1d2c6be851f013d022e01c819b05e600c421085f900ba05140a18bc118c6022c645874b01cf2f6c2068887110a3e4c80380e711221eec2b281a1899a13bc22185871de9066e3ac8757155d05c60658d3b028a050c63a8c990a0e3eaa066c7590c220cbc39f40cb884217e402e803903ca078c0658d1116ea221480387bb081e143c688875b028a050c63a8c9910fe01d4074905b02720de412e81d9189a1a6424c8d368197108402e81a0813f1d64041c6110e6900e600080390196020c5ec80cd19aa109c04f8ce90336221c7c981708337173c84a41718106032c0008bd9019a33542138039013e33a407384e3111a0ce4018826d18d20134176811501d2201464840cd8002020c5ec803903ee333406585f1019a3364215879b0fda30343238ce0819b027c67485cd0842017444b8051086210b46728885111a))) (q (q (ReplayFast.packedGroup 6 0xd2c468403391aa23341d884af11861d5c14d83d311b220b47b188dd0a76231c0ac8f7b074e00cc470879311d506f60de81ce8b631b7431a86de8b47084c021820c8b1f0b1c3cb408b8842022a2bdc2ab1ef115de1d68afc8ab317842ef87668a9f003c005813887eb15dc1fa42438002090a0b1c56902c5152e1ba87f0852b0a542d14549873a1faa01cc41d00710e162f0906086ef0ddc1c2443d88d610f2009c3730025092e054824a84eb1d5c2fa41c5838a09d21bfc75715690c761e2831c85870dfc161453f869214fa170c00105c110c61df88f2870b0e14218454385921bca2a0c21b0ec5139e1d584e68a4f1d5c4ac44f989f2149a1c6c38d071e23c2297c549017114b63c888ea89cf198c58741f7875607da249c011003e02c445c82b50a8112460d581a522310bc6178835c82a7054c4af40338ae616cc2e28661097611fc019876689070e9c247447182b21d5c297425b899a096a1d7c35709050c5e3c0877b132d09be05c88d50f0223aa11dc57b122508a613782691e1900662dd85b3034e004400c81a5010218b410741db874a2f220bcc4e70a5a250a0a9c77d12b504f62bf81da817302e41ad88c10172156411d40b981720f0c463813d01720f040a981791211054e05c83bf075e234c0a988eb11a22324392831682f30efc1e08929124e054c1e18019004604cc08e81790fc6229a0bcc3bf078224a41a082bf07220ebc40a87b704520f5475e413d827a02e447586f500ce0dac3bf86f5128a1bfc4838982827b02e41e083bf07860ebc2498563027a265c4a4890512ae24ec15f815312ea206c3bf84710a8614944c6413d877e0f041e187750922054c2a585630b8a16ec39b83af034e0064011894712720afc4ba87e30ef2150c292813d1316049439681791d760994760454b92a61bf449f449192061bf447f43f589720fd205cc0b9092213f63ba88ea89231d5c477423b86b6245a05cc011035200640d5801f04760e8425783890006014c321858f017108ee11d81a9003206ac1ec854e8477152c11d839b124616cc2e28717123e124c1cd890d073e1e2c48d84fd09220d3c745423b8476152a2a7c38902ae243c029423b873e0e6c2a7890f0b6617140d287170b0e08ec2da82330b6238222dac643034a16c443c423b834a08ec11b8ee90b631d7c3a789968b0f161c11d82371de1161e70882331c39152e0d481ab0a960e222b1c563132e252437f89888ac7158c4a186fb128d161677c8f1d046238922b1c6fd0e0226122a7c0031ef6153c2ac83d9122d156600880192229153e1ec88c08a97004400c801f02ae02c40294549835206ac1ce8b0f16160e222a1c98f128a1bf44c845418cd60eac587452f87860e847bd40bf873a00440d481a5003e0adc05f8b0e8a5b03f447b44f98ef613e2293c9630eee256a28ec66d161d13f60088023032a043a27dc6f505bd13e63c2899489cf03fc08188f489a7134c20d841f1d1d134e6cb84171b311326008801f016204ec45c41f7855607da257c1570eae0eb47bd4493923e243437e89228923243407e88f0890707447eb447d94d61c9450d442f851a10bc1434473802a002c0594471824a0d0c39383b51ec911b6335849288cb17847ce44638d9a003c800424f9032093c0db445d86a21f0222bc86d02f911461d3876a84b715a4082825a888f047c407424f90be1f92121c243049e0e22086c585021a166a222c04b05fa100c2f6876e887b18dc046844c800f001c28e443b800e2ba221cc0070a8104b6003812c8497001c1254437800e149a1dcc007077110c600384c884eb001c13a442f800e10ea216c00709f510ae00384708827001c239440f800e35b2206c00715390ff6003846287db001c3884109800e04221f5c00720790f8e003902a87c3001c23243b3800e3fba1c3c0070b8d009e0038026853f0e6c14f434d808e3ab218dc04507f90c3e00388c10df10b66040804102e900160028d43083e2fb2045c5f901150966307823585061a620f1c7c908a22d1a0b1c0ff02c5072e003825904aa02247d641ad86fa0dbc17a41a3846208d2072cf05017503366df841d1b79026e003809b00a5006e0078aa0800f006c06680e5000e16740e5819681bb141c18240cd800e033202cc3bf00b1032e15c88fa80c70e5c404405986aa3e7a012c3bd036d008615c86dc800f001c00dc8e30efe23b2009c3850699001e2cf859d0b42001c3ab801b1ede3e1400988de800f16840038193003600842ce80d500b23dbc01280631a96126462840598042006c06a8013004b01644c04013800e0fb421784991a91001e01288e3000e0654065875d0025032e01288e3000e032c2ce81ca819706b44b24007804a238c3e183e307c2001c25d8571019611f433288ae802706b400940cd835a2594009c77512c1001e0d182d9000e25ec3ba8978800f23140d180dd004a238c3e185bf0b62004c1f080210b3e167405981e30cea001c7b780cd013a232a066c3e1019a309422b8c1883c70adc0f142d9804a168447140dd81ba235a0f1c01b00a63dbc1b983850002094a0d1c02511c616742cf87c30036004c0108757090a3dbc05c837100a61b147ca40dd8f0223b2066c5a1183630742cf859d1edd00961d98599004a06640f187c2804b1dfc18780dd0346004c01081590786063c05980cd0eae) (ReplayFast.packedGroup 6 0x14d434c84be87ab27dc0628a5484d327dc29d8a54843b1dfc3c18a6e821f011420140db8a020e742cc82b304d2239406b80d902b2165c1e1818f07be1ad408780db043a16642d384ab07aa04ec26284a71d3a1aa474343d58efe29ba134c59907aa06642cc850107aa0acc1ce883b0d6a05642cb83c30c8a09a410ec4d50b4e04ec10e426981b6166408984ab0b4e04ec26284a71d0e3a7471c86a904d227d21eac501031e110c09d85a6843b0e7415988fb0eae15e42ae856b0ed618dc10e83d4888719bc3c7878314a6110c525466f8f06272a21cc4390c5919b6332890a8cd701fc1fb843e876718a401142db9f2a1da42bc888a85af0b5c16d41dd83ba0ecc04d838883370aa410d839d0335015e321805687670b240ef83b28cd3136c07d464d812220a2323c1b9035a3dc22c7c4db0c8d04ae095858e8c8f1cc42a145f5841e233c7d3419b833617d412a4645803a003c06b8152843b0874226462780e601ac10940eb82b603aa30dc47321fd182636e85b10d31180e00f80a9012917f651889a5141e28a414789fc8a0317f42808602820b2c5c597810514f5180e2cc83d6897f0ad425f45ff857e03f44b445018bfe14022fec7870efe1e0c5c8442b888629520d5c42b035517d602490468b8740942e145e5808a3c022e1c5c314b912ae07089ad01fa2812253c4ab094e128452544ab94a612ac52145cb86a22bba2e3c63b12650eae2e583ab0b8e2d622e5c3ab0b9517560dc82b50fb9172e1a8834b1669171e1a78b30843f0ea40ab8389043e086c34c45c5894229522e1ca730e02282a1d5c34907550c7e4158419063d0f4e1e483d28b7f086c15385be8083010409e40a5822a007c052813c8b83136c379422f803a137411745bf875219ca054c0a5015116ee334871a858f0b1c29345b984360aac12945b58ef21dfc53945b38ef21dfc57245a78ef21e0c538457d86b620ea1eac3d506b6407a2bdc017001604522bbc1a50db5158e15786988a8338bc71584e91bf114be3cc888481df03bc143452d9ff224f2054c0a9003d147637680f109c114363348657004513f657f8b5689f311cc81f44f38aba1bc427044f18dc22a9a273c7591fb111a6234910a8233046409a44c9855a0d6447d836d05250e562b38701072912be1e4818c89270ed408e80ff0f4d1246155854088f704740864471823a2da21d9c1a7076511162bf8238847b12445338471047a1214531877d14c908f64f0823d14561e04532423d8922299c23883a10632064c32189c7077a1644532877d14c62eec523847b135e0e5c04e829d0faa1f6c7b188bb100605fc11e89f11fe218cc50c423d843208f4148826911f611143b944918eea299223dc19508e329843bf8a648887160c2508369888614ec062868706d111b640e8ff088d3003c27044458e4a2862077c0ef00ea04e221dc21b054e11b213ac3a104e910de31386de885718dc7ca428f857e0d0c39541538b2e054c0c640ab875a10dc147842b0279029e05380ab003d10e62f085df0aed10de0278ff509ee15da216c55d087a0b72215c2fd0aed041e26e8129020e41e2209c3ad0afe111409e804f018e100c2f48576881f0aa40e6440d81fa134a1fec56901fe027c4054297813e0a5a1f6c46910110f86433885a848f1c9c1da8125048d0f6e278853909e50f5e2be87870afa1de43bf8b9487a707140c643b384360db416382550af6012400f43b18caa008a1d5c341068a2cfa1c3c5730edd0dfe5b0879c862f011c48c811085ef0a9c0c541cb839603f40818a98839729fc07f8b44801300240e542eb801211ea13ac009087509be0048438849700241bf412d801204b2105c0090495071600484368357002413a41a9801207120d3c00908590696004842a82f3002420941538012103a084c009081902fe00483fc817300241f640af80120422032c00910e500ce00483e0804f00241d9402380120e1a00fc009004d006603290ce8023169c3b5400982f200cc13781a9034a002427383ab04a60bdc0ca84c8801300cc13780090356065405f4009806609bc11385bb0b66069c00880230b8a069405c801f0032082c107862d082a02bc38b8008815f069c0d280330032082c18b80ae803300cc13780b9003e0c5c1758019015f0d6c0a9401f806617042d983a9015e147200cc5b30b8a1c5c01980b900321054175826f044e00440118009803e02cc18b810f089e15c40a9839d07aa2c3c29784770aaa143400440b9817213e2175c0330b7616cc0d381a505d6083217bc2f711a905e6470877f11d500262d985c50e2e0044011810f034a05e42b18e8300123a5205cc0330352069488280b8871b1b3c16e4347874e1c6a0d5c1ab062e258a0d5c3170eea257a019c03309fa23ba019c8eb00660f5c3c088d4806706ac1ee88d500660bde29688e6835700cc47381ab07b614b446a41ab895e004401181ab034a0bdc1e9849085ef234417b87571ef612bc0088023068e043c6374347895e03f446142f78066239c17b88d5055a11c415988cd118e232414a88dc85ef0cf425781a7002206ac0d283cd076212441d382f70e263fcc4758331068e234a019c4af05220abc15c82b509262354464838d00660cf414882af057212bc24982b5119223541c680330022008c0d581a5076212441d383d385ee1c4c08843b191aa)) (q (ReplayFast.packedGroup 6 0x1a761a7825c8aa3111c127874515cd14be2a8852e8b0b1fa42c8884e8a771d643ad802287d714ec52140ad856a199405642379e36106478b42338522161411982371c1102d604680b484a70ea41f580a904a5155e34c85568d2f00bc4f989c910a62942349c72316a11a0e3bd86828d231a443bd877717211a465de878517291a3e3be878117250aae2bf8157060a0b74445843d05551a0e3c08b5085573fe408441df94621dec539403380663b7a0eec21b078a139c0d282ab04360f14273868303be07740d382548c4f29743c08a288c1714340e745b581da0452062c9ab018a267a10ec60b066d00be017821c82e3201c313817089e31604278459996e243fa017c02f0b6a166413d8bbb033d17162e289f888630acc218468385563e0a2ffc6290bfd159e1b68b8c85b70b6c2a6c0fd02062a3a0fdc85d03f5143e3c08ae48383143c0e041ab8a9a06aa2a3c5690fdd07ee2b381fa858f0e843f0415b82b60b1a166c0f3059906ae2a381aa845f056c11740118eb200420cecbbb033a0fea33ec09d13a919be4d2866d8f0226d2320ce9b04663a1a1bbc3770c81160639685808c7f190c00180fa8c0715fc16e864f088513d627a80fa8bab3d8c45345778a2a3cca0d1c6bd03450a360d2828d05120dda2a2c0fb0dbd06a610d85d50ca606a224ac545092910de0df869286fb12e42d380bf086e15da03bc1d300fa01da0c2c159030903be1be80ee8217088481a41078792041c08581c510f6054a2ffc65d0dbd17160628a568b671a6430386de8107020c3ce42cd8de20b322d1c6fb1505166e10985a32001160e10685a3152d09b61368808886f12e421b44fd838213f22c0c72315191586391872d143d157e01f90628aa316441de87410ee512c61b684b084c3092413086008a73183401142498b120922293c3bd0e46111a289c63b07c512f62bc87670db61c3c38481a488570e5c2a843698b220da212ec0fd0292097421587cc894f047430144a1878a19b223dc6070871115632f86de88a712f4259444594f244ca217c70b02110aa62b9844284eb019c18c85e7074215cc3ab83c10552086c2a480570a4e00440c98275085d0b1e10d83c5058d097612e830684ff09fc183442b8a721eaa1cfcb3d116604d218ac3151502040c54d431581fa03fc5a4402f8efe00bc526426d84da1f5213fc0fd069e09fa137c29d162500be3c3802e84db219c7b6402f805e087212ec0fd04fd05d61378174849304843968f6c815f0e7c065402f805e02bc0c787bc821b138400e8017167a0922057c0af047a1dfc2b08683023e0ef42e2810c805f00bc2da8583062a16d42cc83a104ba1dfc2c189b50ac211143eb887d0b8a166a0fdc70112f900be25385b504da15e413c86f50cc60b7421585810ac21dfc5498b8502a203fc017855f1032114c0fd8864885716d43bf866305ba1664136857904f21bd435a89b514ba096c50542b18242047c4dd426393fa0d3c518425d857215f210bc45509d9070657f872316b1036e39180c0815f17fc250821d0f7a036c057842b05620f242c1877f04ba085c1d083df031e26d41d0829d03821f645d7881704c6190c5e688fb06b61bd45b184bf169509760c787790b06158412e863e81b7036c3bf89e687230d241c882bf020623a21e1c1bf04290a8618389d28447171c111844c842f1d5c2cb81590af20f0c2b5864f045d07de026820e833b17a42f68bcc815f16640ce847b0cde10ac23d80db0b3216cc15081990cfa0c1437a82dd0c9e196c1d087e1067a15fc3ab83c10ac21dfc065835b15822aec0fb83b7057e0e440578adb0e36040c00882170a251a0e3bf89cc8cfb1dfc558467b87360d6c4584289855e1a3436c42759fba2ab2057c2b1078200cc13a868d0c46083c145828900d641ec11080af027911ee2cc819d085611ec250c4a10efe295223dc5610efe0ef4319847b143d19ce1e2903084eb075413a45a78d1a169a111c223051119b60e890130315077600081dc8c8b0aec1074315862a218c3c3877f15f62a4c5c0864517090c563c3877f15262cfc18a8b808c8b12840e0463f8efe2aaa222c307053a2bd21dac11d076a1112310c3a1019510ae215877f13ed10ae21585610bfd180e1a487c088af04741a484568aa30a7404e8550862b128418a442b885617fe3bf8a4c88571ef42ff818f0efe10ac4e643c387421d5c2cb83c302b2135443185791f2a1dac2ae864f089a0244049867f203d17fe3bf80db13ce26d414e87d710fa29542c184a10b3514be22c83da84cf14bc30c426580ea04ca114c2650452396c1338e588a6b14d422645a78c421b72186c34f061914ee4d5829d13b914d631f838884cb3c8478782651cd914061f58602898b0ad433644bf872617fa195c32b146d129e06d823c85ef086c17b43af878a0eba128c35b0ced082e128820a83530abc0d4424b875a092a222c0fd0f4d110e1d380b90ed507062b0809d03810b6e07f8b38849309bc09e41f7838e0134024813c808300fc0204171841a383c10940db81b604ec2da40db843a14042cc84430a02036c154839d07820f7c10e8171031e066c33185b482e305c40f281f70b69077610d81dc80af000c02b8b8e81b7140406d82db049216d216dc2db0a02166435a4443833211142da42db8b32140406d839d0b6a198c16d82790982) (q (ReplayFast.packedGroup 6 0x1df456741cb89aa2154147821f059e1f643e88365057e072c0898343147e19dc1a781e306b23a2a1a1c2cf043e072c18c80670cb6222c38d8a3f0dd20d3c298821f07420c642b9864f004e164c0a4811b0a450afe1478621057d0b7e049844c857f087c3ea8f6303262b4c10f802508550a3e1ca8a11057e0d944d38393059e1f6440b821f147e0d0c147845f03960b7c5cf445f947e0e54508821f0fb2205c3e88365134e03f425f853f0dea019c215c52517410e5650887d9102e0d944d38a3f0dfa12fa1b2c395043d0a6e14d8365085510c633280d2881b1e0451f43b7876e1d043a68ea4876f3a8c3a38ea887232bb42428a0884bb225410f8391147e2764242877d04b90e8e1d1877517490e8e3be8a3e8723087c1d187e307210e8e10f87d7053a269c1cac195147e1e045114391804a149411e4373968622f45cc41cb832a072a1a0c0ff105e202216fc4fb00cd0b1e74987711d2d09ae163826a84b728a412d89fc858f107420b8e90833f0b745e684e5033d0af671e8ec507e63b0a06fd08101bd0a361e4828c84af117c122c19f005f095c15e877d048a0e8415480cb005d0af63ba8256854b22f43d48394842f15b442e80ff099a085c3dc4279805e1d741eb402f805e1f1a124cec71d1a04fc6e1419981260e220b2c0150afe1d5c16e827b0c9e22cc226813d057a157207cc249103e03e2017c24503320aa40b2886308e61a84218818f06e60edc13c83a300c61f5445d802f054a16343b986870cf61a4213cc18f07420adc2be416585522eec1d086a10cbe117c2068373057e0d0407e83930ada05943ec881705be1bd413c876b074615e4239839104ad06661548511048a06640bb802f0d2d0666163835b02ee117c0cc42678b9e099a289c2211752025414388b71efe144a2f6c7770efa2b922e5caab0dfe2a8a2e0c5af17ed16ee3498b4c8b4b170449281348ad718d424d86988acb0aa426a878514610b6e16d854d14f913ae1ad82f4864f26dc3ba89b482e7083c10a832702e513563be82a88767188c1d944cb8996108420e8dd689973d3c20f8ddc898719dc08984ab0b863a2a256cf27083636f223ec5cb14620d1450f40118ed63e5400885ba8763199c1d84435883e10d21f0c41f0b490c7e1f0841d063d07760ee880c88bb3ccc71484591e550e1e2f6838687c30c7c20b841f1b8d00ce0198022866b0d3c573430387c23db2154c68f04ba272c0c982a884bb09742658a70857b135426e811484bb0974154c45d145d0976154868f0b220af411e811f14de0d3c391819504ba26ca15ec68f095a29bc154868f0606287423e83bf069e0e4c34780670ae60e8416784e30e561f04260888b057a046c013835906690aa63478a0914de16441de845d145e0aa450e84cb14e2019c38984c314b626cc07f845689971dd453744c38d1e11740ca8a2e855311745178a6f14121a3c3ba8195039a29c44d982910ae6019c2b587130c86296c293823d0566279413782a90caa292c2158219055911462b98450895b06544d9447d8a4a296a22ec78114dd0e3e1c7845c855b0ab423e877d13ed11f615682b913e911b63be82568707047c0908abe81a712ec36f409b80e60352029c05301360e0c1b880030c86034a22fc18f08621a842068591005e11b221ac48d09590d562f185e90dbd0b067a78e3308b23d1213ac435008a442a137c2c1077e0d54399868883430e9c3b586f508be28bc0c9826f03422b5c5d98527176106860c9827502a215a407f81a101fe15a41de824f0479068656e81a115a909d60c98275032a29d213ac2750a4e06545544275832a2a92137c19315b22eb45da8bb70e4609bc0ca8a9e84df2eac01288530fc62cb43eb827504dd117e1d3876b0dea3e5432187570b2614a423e819514b628f45258a5307d2159424f845f1096217c1ed80ff136511f632184c3094a2dfc5c18b7d16e6159424f83e908be34a4425885f09d620c41ed84cb152203dc2ae843d03b500be017847c87e700bc1f9416d805e05b2350c02f14351a4601789f2895b00bc256468f805e29a232fc02f149112d601784b48ba700bc3ca4473805e2962218c02f139110360178a06874700bc4f14373805e26c2152c02f14a1095e0178a6a848b00bc536421f805e28ea0ddc06d087d04ae0ee843e80130a9c004821f125e1a840dd83a9073a2e3c10d8f7102560bda0e2c59d0ab904ae1b985c703a2065c0c480cf038a04b4258812b047e044a0ddc92f00120a9c10f81bb12ba095a095c60d048a04ac39a426b9d1e106474c421f854e00245c7821b125e0bdc0e883c504d61a2c02381a50a760b24273821f073a0e8c15240b3816609521d1c5c70a7606040cf81890962167c17542a5878a0a9c0048b8f043624bc02381a509ce0e74135853b0592087c0cb41dd8a5628e2023c65f1281002615382f7011200240ab83a9008e11cc0de81dc808f0024218824c8013011c004839d049b1a440efc7750d1d011e4978009049a0e8c1ce82f701120a9c0e89047054a012c023820f0d8e18ac0ef8255081a1dd4518440d968210345bb4255952a1dd454941df8f02077a059c7810ef62aaa004c2f701120a9c10d800908e6095402480b288e7190c32f800303b90026153892f05ee074410d808908e6247482382a5001206ec2e985df041d1a8610d89351ef1) (ReplayFast.packedGroup 6 0xe1e6ed828f1e990dce3ba89b686cf065401743658eea27321b0c9b913ce149c4ef411980362dc408c4347832a26720b4ca73149a26d452e816913cd07be34581ee86870e5c1b343358eee0aa2193c6e70a710c8614682871e7d0c7e20a86188627105425a430f882a0fc2183c41507dd0bae20a841085bf105430e4059884e016215fc49f00b10ade21280588567108c02c429988420162147c41f00b10a3620e80588513106c02c42878832016213fc41700b109e6214805881bf17ec06f40ef86ea03ba13ac39b09d506ae2ad81aa808f0ad402342718a421472137c5e304e909ae228802e81df152c07742238122088a131c53b05d507be29d83b883c317144e741a181fa047413f853703c1063e7ca83470ecd062610f85290a4a0fea0b2c21b073a0f041c4410d8a6a1572083c1ef134102e6131834b06a2282a04cc271060a0b742b985590b3a1d5c04c85290c56189405c86710a2e16f431b810d0ab902e62b9830505ba14347fc83ad04d615cc16e8657088609e204cc2dd017209c429881950ae615642ce80990082020408386230ac9041e16e862d0cc6180c0b240b98d8211ea04cc19501320e342b240998b4216740ca82dd060a09c42098059013202e4083826f07a2063c138830505ba0eb40ca85730ab216740d0871b098206247fc82ab089a259c5e441a18ae61c2c0d0864f061d02e60838573028a134c2b286cf0c9e0c3c31180b91ff209e64b3844c813309c4182853105ba0eb40ca859d0ae61d5c13c80990c9e188c05c83b304960d7426d86eb1ff2148c19082df0711026604c843884f312142b24271860a0b741d6859d0eae141c168826b887a2f22133c3d513990976260844c848b14ac8428507046f09ac02c4233820e01620d6c785159106a62548058831f1afc3548dd308363cf20c4ca09069e0d2c5c8416d877a2b9a0accf01070e0ffa092c2dd024904a6202805881cb0d5420140cf8ac208f2002c69b025e00142ca8278800b04a409780e508ee1994002805909721a6c13c83c90322033c0c6855f1e2904a6072846b08f21974002805902b2165c157812881a3197406880be825f064c01741298972169c068837c81cb001402c84b9055e12ca068c53b1429033e24e854f0161021633480be800b0014017819306ba010e32580ae800b0014017819308f9001601780850326010c00280d1082a020487f804508fe033633080ae80ab2e1c0a68a94808702141578005082a06040c4802f032615c408380af0eae19843258767097a010c43580550a6102be0578a730f0228ca057c7750ef628c2021c0cf01a210540ac804b08ea007c26e84d909be010c2f18468810b12ec0174055892a148a021c3e101990016002804303261054299404388fa001420a82af047a1a6c22783c902b2097c01785950976064439c8561031a12742a780550102010c057835d035202c407284090109039679184cb03e6039202ac005079200bc2ca818d0a9e0abc24e823d0ac21ce40c884bb0d36113c12f805500da01d4143821b016202bc04280e51e45021620f8d8b091a02140b640e59e2238c420284071ca102be737841f1b25010e002802f09761ce42b08f33083e370a002c2af000a06440c7827b07ad00160578289079220dc0978415023600bc0c984bb08fa00148a1808121fe02b4022804308fe198405f825d035a0bec143870d03ea09c411b80e507ca08c420b8e1e800b12ec2b8819305120f2441b812f082a04a408d859702b20014314828d0a76136c2ae844b003e02b4083826708ea08ca083c107095908ce1fc80e301f608cc4ce89e713ae0e3c4ef4107882e107c6dd40af820e0d740c980ae820f0cf41e48837023605640d4835b020e09143258525064e13fc3e0862684e326744f489df07321f02002c4bb043e001428d854484df36e420b8db684cf3c6420f8db484bb1494261425786aa442a10fc43f063e01620f1c3e900b100be01787c683870d7410640af88da0aa412b80af048905d61d2817480b3103402c8a22824b3e5c0894059843e064c51f81c300b22eec26a4059937e078c10f81c304ba019c18c812500b20d944d3851706e61a6c2b6829d060e0e4212ec1c30276049402c8365134e09741b9856d060e27fa12ec1c3027626fc0f1c25d1469072e07e8334838701641b289a7038615bc52041c3824a21545a34125824a26fc0e183bd0b22087c51f80670e160c6402c8365134e072c07f806302c6149c22b8a1103c604ec1d8826f1605078e0e6836505660a620e5c21f147e01641b289a703c62e6414e8b01090a072a0f1ca3f1776072e3be8b9c838704944df8a3f0eea2e7c02c8365134e20241b08063160e03fc0e18a1106be164422b8a3e8387103c59581cd05220adc5d282711735049651f812510c60e6c06583a2824b26fc50881c3026e08f40928a110e5a28fc39c834906b63b1a0e1c525043d016610f81cb00b2064c55c821f112a01640c9890100ce1bd41d087d90f4a217c3ea88bb06ca269c4318a3f159a03fc2b484ef106214f4267867b15660c4c0e18a110196078a0e1c7250efa0d243b987550d0a1a041334059912a0a3c51f87d51ec6229c3be811b00b219645084059843e019c385831903860164308810905510a3e44a83a103961f547b18659142228fc3be80cb1411072e0e58a3e83c7))))) (q (q (q (ReplayFast.packedGroup 6 0xb340ad8f4504fe0e3416b415b9ac6358402285e502f2056a166c087071a3d3c13f8f45008a42147ac83791dae02040378f13033e1d7c16682031e6a0cdc185874f16dd0b367a780870d660b321bcc38d1e9e09fc2208f4486ef0e9414783b086e30a641468d98865712c41ae40c9804a2b2202ec8070192201c02e8336826724942c7813286431dd45614319834e049216cc2d904fe0a347a142f7851a3b2a16cc3211e990b5e7a782871e810afe15f8194834b008c0d2837685ab0b5c16a42cd8dbe0aa2062c0c5133502260d0815d1eed00be044802e854f0b6401742a59f3200ba140c391005d026604c802e84a7382c017424d890e00ba122c431005d06260c4802e847f091401741dd83ba00ba069c0d3005d04ae095802e8437114c01741db83b600ba033c067005d082e5e4802e83ff0c6401741e9890a00ba0f3cfa1005d075e2c9802e83ab14a401741d38b2a00ba0c8c191005d073e25b802e838b167c01741bd8aea00ba0d3c573005d06862b8802e82f31674017415b89ea13da078ced31d820fcc72140eb851a0a646eb40a98e5a2dba048c09d134901ae5648775159501662ae823f0b69004601780110aea16fc0e881d300b2124403585930122208c2de8759015214941178114815300bc3ac85bd0b2612441d48575179208bc0544091805e01ac02c84850022074c2df83a90a4a03ac33b8925015204545e4406b805e01642488011075201ac2dc81e903ce16840ee821e80d700bc008805900d606440e8813703a60ea4054802f090a0244075c1d5034e073c0f481bd02f1024626f82cb0de603d4283867680d7074439c4059805e00440ea81d303a216fc1b383a9043606440ab83ab06ba016403585530aaa0e24140850109ba03c426f873f02b501ae017819106ce00440e881d503a60ea42ba806b21be1dac126406b805e0d741d583a90aea055c03581371f46164c5e4824d0eae10b2035c02f02b6164c2914059805e00440e8836706ba0eac0ea81d3054e0ea410d81910aea055c1ba8381059a0cac02c80eb034202a428980910389016601785bf075206445e4850b01520b2c39b815b0a4a1684294806b01020a9402c415b80e208f20acc367015d00461b38011015d029676482871d9d01ae17e8a39039d0046008836708760d7403580a5005e01041d481570a4a14a404080170af62f2404c820b05b90296017836706ba0eac0c8823d026e1ce4038406b805e00441b3835d0876055c04c806a80e315841588ec680d70a9c1094011805e0dc40ad83c502ae086c1d485750b7e0bdc0388011005e056c2df82f7125e10ec15383a9090a055c10d83c509ce0b147228337014a05641d4806a814b07fc303860a80d700bc03580a503ad056601783a904a607fc0fe80a58b4200bc10f812b02b101c6017807106f21494052415f82be06521c9d01d0d3d0dc61b38009092209321b2c52b005d0b16292802e854b0fbc31642698c52115211ac5b30db5087611a858282e30abc0e8859b02e106a62f68ae10eea2b8a0d0c5bf03a6007a044c09101123e820c9c7410e8e3b520b4c4cd07f9057e0d482a880af015c10e862c80af0fbc7c0401380261ddc154819500ae1dd40c9802e80af0ae4017838d0b221dd450f8493076a196452e8a0b0fc61fa429287d7117e08f439c829d0c020b141a386790db61b7432983b280271ddc154812f06ca0ef43ba802f057207340ca856d02be282c2b78bc50faa08f47b1852514ba05a415280570c86004c1344193832627320cac19514020dc4512836713520e4c4e0802f149a1dd43be8a4f0552218c24282b9148a276c0e68397094e284a0caca4d032a1e045124195949a13540178393138229340ca89a907f2293c1d081a10196284a1fcc77514990e4e0178193144a0dc63c08a4c86c322d4887434793ce0a843c089d6854300bc0ca802f068e27a40c989b9077a16440e5823d00ce1bd44f3899d0efa0aa415c8bbb0a52276c292856d13be03fc0f184571062275443281cd0fbe0a821a3c77513cd072e1b889d7039600bc0c983608397279c1b889d70396274c431877513d1072e0178347072600bc0e5819313710dc63c089e6861b289c183c78114a90b66242845a85a319f44d1424f949e26dc04e89e8842f0b441824151a1fe0b6201bc56901fe13342c48151023e0ef40128bc5088e093c3f187e50e521f5c42e87d102c613b40a382170bb200dc14483070f421c12086c19902190ade15b830c829f3e4c7dd814f061d0b861b8836f06d6083c170821287e3187c7f2436386c6374a1f7c3ef005d0b4e1b582d287df18a415487770bbe1784272862905520fa63be8a7287cb006c800430d861a3cea1b1c2891e790c361448dd0856f09fc1478dc885670a346cd405980b20c3415b82b31b7d01667938dbd00b23cb2186cdbb04f23ca20e5c11f0b16072c07e834f061a1a741b187cf0e8225aa0d6c77d03590e8e1d18dd505123cfa1f0c5cb150d06660cc855c87470e8c1478dca87470adc1d143d79b0e0a2471543d59e5a0a1c79340a1961602821cec6e712790c761b591008337122c2468e6080270e7400985490436066c18e42d585aa3a7a1dcc77516b507be14281ee876309fc6e643a59e820a246eb43a384fe37521ccc42f04d50e56442831e8723064c06c438f89460aa21c6c5a1005d) (ReplayFast.packedGroup 6 0x447459b800303c6026416d8113058d06b60d382dd1f2a29f41c585671012046c09887d50baa2ada092c1d5071a069c16287310e66042416e818f024a095416d82a682e3075419e874f04ae1ccc11c81ad0e620e34162851f02e22bdc10b417184ae1ccc11c833d0e9e06b41c68171058a08fc16c42578eea0d443a481a90c4608e45194217842e0a3211fcf9d0b5a155a10bc38d05b210dc071825703da0dfa0d6c38d058a18ac232851f035a08040fa837e835b0c1c5828298835307540374083878e020c13940dd8606151a06dc63504c100662e78018814b0e341c7821f01ba0f9405280db047a047c016c1ad15c21e0401640db8352036c0af80dd0a62087c1f2891506b202944f782b706ce0a1c0a0845b046e141c1bb41a981ba087c23180a505ee1df41cb40dd871e0372073c38708b50376097856481b7036c097821f073a159206dc23d043e0f94052839d023e06a410f83e5014a05e429880e701ba065c033823f02820adc1ac873901b601ba06ec0dd0279039e09d875721fe039c2cc846b02ae085a1d4c1e9015d0e761d8839d032209162cc82b504890e761ce819704f60ea21d8c38d08fe19841d4c0af073b0e3411e82b9064a04bc2d883e5014a11140fd82b0850f38b41438e2a85ab065416a83470c9206c21c7c129047909fe13f848b091a399a1bac66107e90d3609781cd20d90d2e3918266867338cc28a8e02864f14542bb848d1cc501563c0877500a90af615e8ebc864b0e3401042f987b20be2012c0250f022d02012cb4d064a16ec0128679004218ac094c12901950c965a8877d14110c360788ed6843b126c10e42cd85720d6c32382cc85e704bc22242cd85720e6c1ef8375053e21a4100905500410a9e1f7823684f339ac1438e6484c3179c1934255833e0a941ce422787c21c642d18a848197032c097830c8197270c1c78a550f02289c0658bbb059907ee1ac805c83cb04bc09b41c983920a3c1448e648393364413f8d8e838f02443c0877b054e093a0d2c4db09ae14c208bc4db0349016e48a834680931e044e6403182420c82016c1ad158d00ae0168eb70056022a016c07900923b7413c802b0e9a0b7a015c27906ca2224423863d1d6e016c0158031005a38147668e770be20774237844f086a390c0dc834c80b7223419c832504f101266d8827906ca18542f781c905de19dc02d8049022e071c04381e90d5e0aa202dcdb104f20d94702802b00b60d9c08984ab1ced016e1ae830103ca3aec02d85fb03f5072676b827906ca3b1c0a28e7705e6089c08940f995122a4c07c826104aa1df40e48679054a09ac3858a910c2604220a4c4cd0ad203fc1fe84ed10ca1f4c0a48121141d07060e081690b0107ee39e87b2836f09ec05740c98d361d4c16f88891f3603241a583cf0d062aec0db813d023e1f9407b8824819303245c28b3f0ba607ec3f141f780fe07da1d2c49b12221cd21ccc48b0932397a0a6c4ff02990e5e060847115bd00961de858500490b8e1718112870f1e04048c1950122275a0d0c1a109010a661d18b09051b0e1c14c828d1ba90e463bd850e836b06d47e3831e84570afc1154377856e1d3c16c4307843e08cc3a7874907de0e8c7ce837684570c1c11589c3025e289a11cc399054908ae1c78383061a032e4d58391034e08e41d083eb0faa3d8c45380cb04550e460098a56871f0d9c186438385520e0c3be8a5487070e3c0ca40198bee185c80e801883a7074c0c6409f899a03fc0b18569013d0a2e10381f5088a0a2a17bc38316ce047456e404d81d2013400f40a5814a09fc17b43858a9e04dc0c88ff286e33a3c1448d9885ef0bdc05240fb8dbe1b742d883550c1e14ec07d867482b7056c1b8828f1d3103ae0758f4f051e3772069c2b901a50de623384a485f72eec11c80b685af26d40098a72856f0adc1ea42d58c6e19d215bc27f051a3ca213ec677074502a639180a8845b12c412641b386ba1cc41d941b1845a0a3c1c682b703620b54584804f1d362c24027827d09560a9415981b285ab0e34116828f058a08f409482b70a063d440d890cd1d36067c0a28f2f027e3b4452a8a570e821e340438a27025e43da166c77514ad08b61c682b7045a140c1628ddf033e08f40948a5514ae1d3c3c686fd1b82289c1ad8a02845b0e3415b81b1219a3674116827d09560a94159c35b015d09f61b382dd015d08b61c682b7036243346ce8dc1036612ac113c367017106ce07185e3054a0bec83b8275015d06c61c681b11ba20a346ec41b1851e0a647a44123939e004c4cd40e78016005416e813b0161028e15c80ae80c310cc18d403d83ea080410483ef1c723a1474380bb1d12181403087f71f76028c6fc90ff00da048c74785dd007a039c1168fd3036a3a6c1138e9f059e16644f783670756015c19b86610709048e1048e89040202ec13e8e9b0c82175c0d8908505a9028e05181230366113c74785e51d35056e1598d9881bf3acc043406f82b601bc1c6828d05ad01be166804506f213dc807838d02b642141468f550bf2021c2e48045226639bc80080810e9a1ab41c88ed300de3ccc06f8f1086f30e34166804502b614141bc9133051a17e473783911e6605048008ed2872342147aa874d0b9a080c0f88f231e221aec5ef4379851a3a82166c15b071a03aa0adc15b1bba0a3c1c68f4e82b7)) (q (ReplayFast.packedGroup 6 0x112032c00b001e04bc0ce823f026a147c33b8132808f05e402084e310422c5403d83b3161202b413780e30c4618a429d838d008e0ae40ce80a10a6206940428523036208d4032867b0542170c2c3404789c601044108b15008e01ee1c684490ca20682023c4e30082208402180410766009c0cb84e3008e07cc1ae83c705920cec0d98530808f05e4013819709c60104584804507560f1c164818d05262392022c4e300822c24027826f004e0e340708d95051e3a22020c179004e138c0208361008e038c18d807b008a400488584f7010244cc2d585ad01a6005c0cb83d303a61a641e382e906ba0eac0944047804e138c0208361071a08dc01380410182186c06582bf0206011c048c38d050e041c22d8021056e1e041ad8090808f026401380410182186c271836103d2011c33b9077037209d40554099818203fc08180270082186c06582bf09c60d841c68099056a07a40618315044e078c79f409989c60e3406580c1057e009c020861b06c21504083826b059a0262060c38d004e0104122847f0cc2138c1b0823701560c9407082b906b619ec1cd83df12da102a055c0ff01650266127845b0f1a0242029c0cd04550106271814f00820c940bf80cd094901060a784e300a60de431d804103b2183c2b1405389c6014c0ec82af0131014e0bc8531038a038c1c684f70d8a12940058053119e034204cc4e303b20ae41848179071a071429880990d3216b46b883fb2216012c24a40998b560304885804b034101060a7802709c6038c10782af0c760e3436281b10d3225b42d5860d031e442c07585b7009e0a340ad875f0e82048a013c4e302b20e3413d8099060a0b742f38531015607a41d6819106ce06f40c4804102a244cc4f78017027a428457982b704ee08ac013826704f108fe15c834c846b0e3411a414f871a087a06dc38d0c1101a601d814e806f01a406d402d805a00da0c7c1a7031d04a61c68128845b0e3413441cf871a17fa0abc1cf0cd502660ab809884470abc1be4217871a169a0f0c38d06a90676052819c83bf0e342d841dd871a1b6a0ecc38d0dbd068e1c686dc814b07fc03387090a06193c1d98365058a0292035c39100d5057613d815881e31e0422d40df8376416a043c15d0331015e11e82b100ae0ae409b873907ba3b1c010838d1da6021c5708bb310a60ab2043c6b30d4e1ae40438edb0fea3b5a02bc739026e0e347698ec100ae113c06f838f1d823b4c06f869b079a0c4c3158859102203c412f82a281bf0aa435e86ab0d6e3b5c06f8eda80af04dc39c80570345043e08780e51472002c2fa41a39d823b4c76b819501e2097c1b381d91c0a11640d18ecd03ba3ada078ced701b203c20ecc4f901e1015e39c81371da6015c1c1411d943e04744e641d78cc209341118ff881cb0e3407241178aa6045a0dacd910932374a0bfc38d0da905d63928a1682c706f40ba4123955603fc5dc40c5946226d419f8a5c818316ac30381888027048c16b80c106e606540bf80130fc61fa44fc8a5f0fae217445f83690d0e03fc29781628183078400980c48063047c01880c0835b01fc03e801e805b162c08f80ff0ad215441af802d0f821d1413641ab8ef61e045dc414f8bba053a06dd0070d2a181406d41a986ae044a0cdc00301a105ee177826a82e31dec3c08b6e82d30d7438d822c8253032c0cd83991e6104962e881b481bb1234244401987e2399471f80191cdd036e3d9812105d5031e2fd830b07260bfa05ac6bd09a101be39d817a804b13342b4816901fe0a5c5ca4021804a13543a48775016a031c1a4834f01b607544fd81ff0c9e019c11c870b07660e34010860d00dd036e3ba8a20818f0cf415c83bf039a0f7c1d0834f141902d60138025804a1352016c3ed0a8d00963a9874f005a031c05a802d0e721d4c3a780c7071a0ae4097834f039a1dd40128abc818f031c0ff806701b641c419240c786a20e3c3158365024a032c1c686e706221b7401987650b821c6c39c875701ba3d2c6a08499018e39aa06ec0cb091a122c06e4125860a09ac08982db1d4503762e087390eae0e34373803306221c6c3b286dd1ce23564063c241091e19cc06c40338dce0e3418890710da900b63a98749018e03743a78351069200cc1d5864b04722d4c311802c81bb07a419e812f05722eec1d0834906ce0f7c05b83bf03ca08f450982d105623812063c0c701ba08f41a4834f025e1dd415c8a0d039a0c842938b6481bb031c3a78749067a0d441a4834f07721dd45a08b8b170e0ebc2c48b27077604940c88273152a046c06e4125888e2b2a063c365071d02d61a88775146500ce1a78351067a02d4325823b04f6176c59d8a7d06da0dac2b385890666046c0ec80dd16721c3c019844906ea04a205ac34f06a20cf402b802d166e2dec431823916f207642938fd7078e2b1202bc62b071d00b60f481a70eae0e347ac802d10c602e2016c531005a3b5c0a08ea5018e0b040b58316805b05e46b08509005a37740a28ea52182031c160402d88660b0401f80b4804f11f43be834f06a21d2419e81251412077c3ab81a7054a0e9c01687330356009c31c848f032e075c0ab85190ab900b61d78b2503aa09ac15285e700de015c098802d10a62dfa092c775069e0d443a4833d058a05c459c8b4103aa07a409281a9035a190c33084a50d9e) (ReplayFast.packedGroup 6 0xde014802b000a010c15c82af056a0d943158197009220e402280050c561a6c51c803f1bfa18f47014029805600140218015057208f415a8365023e012c0c88049107200a40288a39007e00dc02781130352100c2d78082806f050c09f80050c561a6c6f88dfb1bea022c0f58885006e37ca028c015057208f4021800500560d9408f804b0322012415a8839055e18ac022404b832e014c035404580f6004c0574029802a0ae411e811f000a010c21983650c56145401283f7009e012c01480691b12064401f402580560014021843305720abc15a83650c56009402281910092418c6c5803f00f6035c009902d0166014407f8d9e808b00141b28197008a01aa012c0430572005400283650b82100c012819704f601aa012c00500860d9400a82b90b82100c01583e7047a0abc15a862b03220124831807b002602cc028814d00420092028c2b9056a02cc27f81ab170a008402a40298bf2047c15c80050d3600a41fb804f00a2012c0348191007e36146c0812501fa19b42a64069832e04f40354049878e074a023c96d0621011657c82dc8057001400a8739008610cc11e83650c560e3434d8045008e2d8c3d181210e5a00aa023c00506ca005415c804308661e040028739047a18ac1c6869b09fa2d5409087a300573b5c0158ed2808b011c00a873900860f9c15c823d099a0524022804901660644035824702e20ee2024c043000a0d94024805384f6104a024c015057208f402180050e72011c02283e7029218ac0e0805300921e0407c4053800a005439c804308660ae41b282a506320d74124404585720f9c0a48045009202bc16e89b48093001431582b906ba10cc15a82bb04220f9c15783650d8a0bf409480731f4e222c05182b90cc20c140e0803f1c51011615c83e7029200141b2862b00921b1417e80450cc208e42098613038200fc0f58e28808b02cc0c8804503b5012615280ae808f0ae423e404380860abc00283650c56011c22480130145011e021838d04a61984051404382f2005415c823d056a07140028365009202dc59e819102de05ac04081ed040607e40d6808d00a60aac0238043066e0eac0384047855e0ad4002862b1222011a032c179070213ca029c17905860bd2024c0a300a601240c8803f00ca01a4040c0050c56053a034c0050c561a6c0f682031c26388c70f8dff0c0a173c01b839480cb0014315869b004201940a081451c0638046c182df03f2221c0348dfc80cb0cf40c882b9000a0d94032824d04d60db41b5811307560cc40f68d81028637ba032c33d000a18ac1c6821f03da01946f78df31bf637dc2e780c680cb064400a800506ca18ac089831904721c2c362861301061ce2024c2b9009226f2029c015057208f4002862b071a05dc2c5811f077a065c0be813d0fca03dc3e8814700f2087a023c96d02fd011607b816d00d5010e002862b074a0c440bf401583aa00160028015071e0b1452f877514b900f60978027819e015a00ac0150c4608e401e8027074223ec002812f014a27145dd8367032a26b452e8a17140a15b40ba83bd1261005601e81ff033a2eec1c6822b008620a400680150102087a021c179004e00f40ff86430006029432d806706ce069c17d819d177607a47fc9089012100f601e82c5071d010615782b9056a0a440e58195017219bc14e87db10060d0c14d821913d500fe15c82b5038d009e013838e807b001431340278572001416286268027198411d864b02fe222c34c4005871a009c0208043000a0ad410382050d9e08cc010801308fe08ac22d83d6802701040028045004e0ae40cb838d0086081c1028233055e0ad45b888a10cfe11f2002c04500860104311802709c60e340e28013008e154c22483b3007a11fc0ee803f000a065c5dd86990cf6170c13e400582f21a64002813113d900fe0218013071a00f423f80410c4601140e280470896009c10482010b3200fc72387ff05a6054c0cb403d8082010c06586c1007a014c03282f304fd01960bc80130cc2010431484e30c46010c02281c5008e154c03285231f3a00f4029812f071a0e8c2e1867b06b60a0418382670391019601e80130082188c0218045038a011c3608053025e032c2258f7304fd00f60098661015e0104360802709c60e34097806506c2082410081f505e60a2c094829f007a08a4010810480cb04bc03280130082188c0218045038a011c36086610196112c01384e3071a0a240da828101aa026c0d788b504a20dc427483a280cb004c0208623008601140e280470d8211ac332866101960e3478f8f3d1c5612647328347015e08c409782810cf602ec53c8a96808f05e41c682530c86066a009c179038a011402180410c4618a429d838d01960afc02380130c861fd4001855d0a3206540f18f3d0ee23d02009c04702f2032c15f81c5008a010c02086230c5214ec01384e3071a06540f18d290aba136c08b818f015e04bc009404782f2032c15f81c5008a010c02086230c5214ec01384e3071a154c2ad804703ba35c43b6822f089a003400a811101020dc407f80e1047218c416a89b6808f032c15f804300820e343fa88290c9a003400a808106c612640e4404589c614c2021c4e30a62138c0208821004e2c2458a807b0766011c03281970262010c27180411042011c5848b1500f60ecc032835d0756))) (q (q (ReplayFast.packedGroup 6 0xfc000c009003a0014315802503be006422680270346086c0e283650052085c0228001032e13240148027038a0094002821b0c56068c0ef801900120074226821706ca01140008031032d00060bc86430006001431583c900560a0c10680010bd62c342ae80230de2090a014c009000a18ac01281df0032009c48e8365001e03940d18015071a035c06d805d0c1a00a401740458472042408984df206d009e0bc802500320014004800f002e007410d8643000618ac0ef81c502b21d5c0f483ad167a082c0b1844d00b10026002862b004a068c1b2821b03be00640048045008e009c024805d06ae15ac34c888b06090126023819100120362023c0270012006401280050436190c001862b0346071400a8365009601242e38065009e0d640f88197078e011c19d404f800a0d9400a81c5004a086c3218003003218ac0d180270092171c03281df009e065c1e382590661013e0138019008a00140248025043618ac0ef81a311f607341d0821c80930014315802503be068c02481fb032d012e0138019000a18ac012838d009601240cb835902560852025c179003201140138009004a001410d8643000618ac0d181df038a00541b2838d0b8e053c09583e703c240b461d821502e619d411c83590a5a08f400283650c5606541a384ab0cde0edc04e809f14b901160138915075100de002862b03ee0452013c02703d200a40574027801200640128005043618ac0d1856b00120064002862b004a068c10d8365071a196c087802706a6087a013c019000a0d9431580250346002410d865b021e005439c838d0d36009c1b5824d005208f41e58191030e02dc01b835d05e20b3c11c817b0be6087c02f8883007b04940738338806f00640138005001200a41e58191016e0d9431580250346086c32d810f002a1ce41c6802f832a033c23e845c8053005401e4027800a009410d80090c56068c0e2801506ca00a40e9802702f21d5c3218003000a18ac0cb8305075a00bc2c1820d04261c2c17381ad09c2021a017c3ad060a1d5c1ae82e505e20e24729813c8053006400283650c5600940d180090436196c08787570c86000c0ef81c5002a125c2e3814f00ca01fc1c48835074e0e840e1400982f2006401280050436190c001862b03be068c0e2821700520a143268259001207a411c865b0212075c2c1826307420caa004c00506ca00540e280250436190c001801900521934032862b0346077c12c8285005e0cec00483a4805f05e400a823d000a0d940e280250436190c001801900521934032862b0346077c12c80bd005e2c34107820d00f201fc19e83d300de01ac018c015004d00be002862b0346077c12c8285042e086c3218003045a090c0f7853b041a05941ae40298056009400c8015005207a4004823d0e7200c2015c179095d00a60bc8025000a00a4250802f042e006410d862b03be07141c6802b0cea17a410f807f07a600c60188561009d00ae25080cb0c86000c002862b071a08e4084802b07560d7419382bc805705e43ab83c100ce0e84015402f802a08f2015c6e91cfa0432014c179004a001410b80190c56077c10d80150e720e9426480490496065a00cc025039e001401b82170a760064262821b0c86000c31581df0346071400a8365005200ac0328045050a023c12c802f071210cc1708644808b05e401280050436190c01b80290c56055c00c83d30cc2005411e836500ee128400f887b0216065c04b867b00ae13c405485c302cd00de0bc8019000a009410d8661002a08f432180030c56077c0d181c506ca0e34023869912da183c2708037043e00bc03e81ad0896022403281e706f6029c19d81d3032e015c018834b187100be002862b071a087c01781ac80330014012821b0cc2005411e84c5089e18ac0d18365071a1a6c06580450c1a183c34685b701ae00dc025804f0326014416f8889108e014c75f80191d71014e002869b06250146002862b071a39042468ece809f0014315838d0619012e002862b071a1a6c28a804b1e463c447a78f550e9a0062025c515000a18ac00e8157091a39747348e73016a37b40ae80b0808b05e400280250436073c32180030c56077c0e2853b0046036c26f855d005200aa021c67b015d00fe0978359004d00de002802504361984262862b086600dc01f820f04260acc15d403f82f2001410d8661039e131432180030c56077c0d1838d01f6137c1f14037800a0d94012821b086618ac00a81a303be00dc4678698806f05e4000863f12da138201ac0050c56084c17082ed06b616a2015c179000a088c012821b0cc2131431581a306ca0e342a9846b0896119c10f807d035a2494165867701ea19ec1d7816305e22bcc0cb820d07920a0c0c64029800a009410d8661002a18ac0d18739008e1324057402580560c0400280430866005415c823d056a0d94315838d0d3600a401b8da71b5217e40128a391b42174418f88850d2a401c65d80391b4636340f58a2d1b4a360c01f8035032203241678124804b00143158043086600a401b8da917a60e346d3802b05720c2415782b506ca0fdc00980cb091a122c6c68dad01b21b14047896d02ee06441e38dab0c5e00940598daf0e8e13fc1a0875f1771004e00283650c5608ec32584c1002500de002804305720d9401b8045082602ba022c2b9036d) (ReplayFast.packedGroup 5 0xc74077820f20ce082c03685a504460e7a004c003055e0004002836501d200240898037032207441324009800200141b2800906ae07541c24009800203a400182af000a0d9431580091fe610041e14009800a0d9400090c100060abc315819103aa0c8c5c480350429000e0018367015e001e1c6800503aa064400083650c5607a413d8413075a0e7c06f820a8007000c057800503aa001415c821b0c560c94097800300020d940f2801b06b2073448a88fb0e3e19dc2c1811906da0cbc03a860f0b4a02fc0048007098e008471340078002079448a8359000a18ac15c821b039a160c19788fb025e0d940018677064a183c03a836d0b4a02fc16b4003800200140ea800305720e8447d81e48007004c000800503aa22740f480b7071a0d94315869b0006071c0038ff3001628c4006800f1c5a388416f83d1028a221c70c8d871f7607e47fb805e801f07a405b800506ca1a6c00a82df001e221480380170072379c0a28d7e802f018401c8de8802b00143158e231bd60f441a281451c3636240f680dd1c29003e01d80050d360b7c2e788871f260c3c07f89b4801b0014315838d0d36378c6fd8df905be22148038038801707a400981c7000e000c0cb8309016e00840bc8001030600140ea8757034e0d943158e230e9a1d1c7138e290e7209c4019832d025a1d940cc4007800a00040ea854f001a000c0cb801303d202dc315800b000e05fc321864f044a003c3ab8482801f00140ea823d00260102005c00500fe002c006800106ca18ac10a804d037e12ac05c8df4800f05e4002800103aa00341848757034e0d9436282a5033e09742844003800a075411e833d00060a940cf86f50002046c00283650cde03143c0825a80070cf40008197030600140ea830903d21d5c08d83650c56193c001800d0016153c112815506520d5c17183890eca12ac1db80c48007190c0cb8003067a00040c1800503aa08f4184889d002607a405b875706ca18ac1c68ff315f206ec09c8155003e0ca41ab8a97000e0e2404a838b0eca154c2a18109001e01040d1400f83d2004c0048001023600141b286c5119e01e40a587cf0fae12ac002862b076e05844da4009800a0d94315845b09560eda003c757034e0dbc04981850499000e0008183061207a43ab801d001e005c093835d054a0e9c3278225000d00060bc800506ca18ac1c6869b002a0714012821b0346077c32180030032002400e800f01ca009c48e844d043e00040fe81f10052035c06d896d00be17cc2d5860d00461d5c0f4855d044a03b407982f9110608f40b482cf007900a6002802506ca0024013821b042e0114011c0af002a)) (q (ReplayFast.packedGroup 3 0x47445387e30fae2054001813b06ce019c1a389b50dea12fc03180079416218c52e400580021352001c00105521ddc1f44001800600141578217000208e40214001800a0004005800703aa04da003c0050016001c0048365025e0eac1ae800d001e002c097835d0756000c00282af000e086c1b286610985003e05b84ab0bfa03c46fa400d80160d741d58005000e0d940f484c28017001c0018005055e18ac000838d03a2002c0cb8181024e062c110812d035a055c095820e8017000c0e88005055e086c3158359122a160a003c00900060014157821b00020d943158191000e00440ea8677026e006c08081d1152e) (q (ReplayFast.packedGroup 2 0x7fc03386430dea001c11e81d5058a0004002815f032a29740f180ff07b6216c4308f63109a19642308a1f122a116a003c3bd000a06542b68bc5005a001a005c00105521df44da400980020cd2002c009000a00042b24005800a2954000812f139a0aa431989f7052a016a004c0010aca04bc00289cd143e) (ReplayFast.packedGroup 0 0x856500020aa409783670012002c3be8003139a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32653 : (runProg 6 (evenMask 217) (s32653,get4 s32653 0) p32653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h35 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s32653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,Z6034,Z1762,Z1762⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6922,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3765,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,Z5118,Z1191,Z1191⟩,⟨Z1974,Z6216,Z1974,Z1974⟩,⟨(R u63 Z2802 63),Z7209,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u12 Z473 12),Z4213,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1360,Z5466,Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z6476,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2965,Z7541,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z755 80),(R Z4644 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),(R (R Z5729 u103 103) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6714,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1828 35),Z6080,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2660,Z6984,Z2660,Z2660⟩⟩,⟨⟨(R Z269 u8 8),Z3843,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1225 u8 8),(R Z5175 u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2032,Z6272,Z2032,Z2032⟩,⟨(R u64 Z2845 64),Z7270,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4360 u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1392,(R Z5529 u124 124),Z1392,Z1392⟩,⟨Z2231,Z6520,Z2231,Z2231⟩,⟨Z2999,Z7663,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4755 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5777,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6765,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,(R (R Z4866 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨Z2731,Z7062,Z2731,Z2731⟩⟩,⟨⟨Z315,Z3889,Z315,Z315⟩,⟨(R u93 Z1281 93),(R Z5255 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6380,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2867,Z7341,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z568 12),Z4436,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1416 12),Z5606,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6606,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3053 64),Z7746,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4775 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),Z5886,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6834,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R (R Z4889 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1947,Z6164,Z1947,Z1947⟩,⟨Z2774,Z7124,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4030 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5307 u124 124),Z1335,Z1335⟩,⟨Z2133,Z6432,Z2133,Z2133⟩,⟨Z2893,Z7490,Z2893,Z2893⟩⟩,⟨⟨(R Z692 u16 16),(R Z4544 u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5669 u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6666,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3170 64)⟩,⟨⟨Z988,(R (R Z4807 u8 8) u72 72),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5988,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6876,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3545,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1035 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u35 Z1774 35),Z6046,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2603 113),Z6948,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z5127,Z1196,Z1196⟩,⟨(R u35 Z1982 35),Z6224,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨Z2810,Z7240,Z2810,Z2810⟩⟩,⟨⟨Z492,Z4314,Z492,Z492⟩,⟨Z1367,Z5474,Z1367,Z1367⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,⟨Z2978,Z7552,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z759 80),Z4666,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),(R Z5740 u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6725,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨Z1096,(R (R Z4852 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨(R u84 Z2667 84),Z6990,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z290,Z3855,Z290,Z290⟩,⟨Z1229,(R Z5187 u124 124),Z1229,Z1229⟩,⟨Z2042,Z6280,Z2042,Z2042⟩,⟨(R u64 Z2849 64),Z7290,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z551,Z4374,Z551,Z551⟩,⟨Z1396,Z5547,Z1396,Z1396⟩,⟨(R u108 Z2273 108),Z6538,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3011 63),Z7691,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4759 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5792 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6773,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,(R (R Z4871 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z6128,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7084,Z2754,Z2754⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3990 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1293 93),(R Z5265 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2082 u72 72),Z6394,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2873,Z7354,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4462,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1423 12),Z5618,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2316 109),Z6614,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3059 64),Z7803,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z936,(R (R Z4779 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,Z3390⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3719,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1158,(R (R Z4894 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z2778,Z7135,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4036 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5422,Z1344,Z1344⟩,⟨Z2156,Z6440,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7501,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,Z4556,Z696,Z696⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5695 u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u84 Z1019 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1723,Z6000,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6891,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6056,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2616 113),Z6956,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5144,Z1201,Z1201⟩,⟨(R u35 Z1989 35),Z6244,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2835 u127 127),Z7251,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4333,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1374,(R Z5484 u103 103),Z1374,Z1374⟩,⟨(R u35 Z2203 35),Z6496,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2990,Z7610,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z807 80),Z4702,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1505 29),(R Z5747 u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6740,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1107,Z1107⟩,⟨(R u108 Z1858 108),Z6096,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),Z7014,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,(R Z5219 u124 124),Z1236,Z1236⟩,⟨(R Z2054 u8 8),Z6350,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2853,Z7310,Z2853,Z2853⟩⟩,⟨⟨Z557,Z4388,Z557,Z557⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6550,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3041,Z7708,Z3041,Z3041⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4763 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5824 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6777,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1925,Z6140,Z1925,Z1925⟩,⟨Z2763,Z7090,Z2763,Z2763⟩⟩,⟨⟨Z343,(R (R Z3998 u8 8) u72 72),Z343,Z343⟩,⟨Z1309,(R Z5274 u124 124),Z1309,Z1309⟩,⟨(R u45 Z2090 45),Z6408,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2882,Z7372,Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4500,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1432 12),(R Z5650 u124 124),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2321 109),Z6622,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7809,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4799 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u64 Z1624 64),Z5966,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,(R (R Z4899 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨Z2783,Z7159,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5436,Z1349,Z1349⟩,⟨(R Z2160 u44 44),Z6452,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2939 113),Z7509,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,(R Z4580 u124 124),Z714,Z714⟩,⟨(R u93 Z1487 93),(R Z5709 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6684,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u84 Z1023 84),(R (R Z4820 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1736 u33 33),Z6012,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2558 113),Z6903,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1821 35),Z6064,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2651 u20 20),Z6974,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z255,Z3823,Z255,Z255⟩,⟨Z1216,Z5150,Z1216,Z1216⟩,⟨(R u35 Z1996 35),Z6256,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7266,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4340 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1384,Z5521,Z1384,Z1384⟩,⟨(R u108 Z2218 108),Z6512,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2995 u124 124),Z7635,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4724 u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),Z5754,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,(R (R Z4862 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u108 Z1862 108),Z6108,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2714 113),Z7045,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R u84 Z1245 84),Z5237,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2068,Z6369,Z2068,Z2068⟩,⟨(R u64 Z2857 64),Z7324,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4410 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,Z5601,Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6558,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7742,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4769 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),(R Z5850 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6821,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3366⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1145,(R (R Z4884 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z2770,Z7099,Z2770,Z2770⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4014 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5294,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6420,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2889,Z7390,Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4520,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1444 84),(R Z5660 u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7840,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4803 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1644 80),Z5980,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2530 49),Z6869,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1181,Z5093,Z1181,Z1181⟩,⟨Z1970,Z6204,Z1970,Z1970⟩,⟨Z2787,Z7202,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z460 12),(R Z4180 u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1356,Z5445,Z1356,Z1356⟩,⟨(R u108 Z2166 108),Z6464,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2956,Z7517,Z2956,Z2956⟩⟩,⟨⟨(R Z745 u16 16),(R Z4612 u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z5718,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u84 Z1027 84),(R (R Z4824 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6909,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6926,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1193,Z5120,Z1193,Z1193⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨Z2803,Z7212,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z475 12),(R Z4242 u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,Z5467,Z1362,Z1362⟩,⟨(R u108 Z2176 108),Z6478,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2967,Z7542,Z2967,Z2967⟩⟩,⟨⟨(R u80 Z756 80),Z4654,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),Z5734,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6715,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6082,Z1830,Z1830⟩,⟨(R u84 Z2661 84),Z6986,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z270 u8 8),Z3848,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5176,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2033,Z6274,Z2033,Z2033⟩,⟨Z2846,Z7280,Z2846,Z2846⟩⟩,⟨⟨Z528,Z4362,Z528,Z528⟩,⟨Z1393,Z5530,Z1393,Z1393⟩,⟨(R Z2241 u99 99),Z6524,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3005 63),Z7665,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4756 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5783 u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1128,Z1128⟩,⟨(R u45 Z1873 45),Z6122,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z7066,Z2734,Z2734⟩⟩,⟨⟨Z316,(R (R Z3978 u8 8) u72 72),Z316,Z316⟩,⟨(R u93 Z1286 93),Z5256,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6382,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2869,Z7345,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z573 12),Z4442,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1417,Z5608,Z1417,Z1417⟩,⟨(R u109 Z2313 109),Z6608,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,Z7756,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1582 93),Z5942,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6837,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3713,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1153,(R (R Z4890 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1948,Z6172,Z1948,Z1948⟩,⟨Z2775,Z7126,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4032 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7491,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z693 u16 16),Z4546,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5690 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6668,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6884,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6050,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u113 Z2605 113),Z6949,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z5132,Z1197,Z1197⟩,⟨(R u35 Z1983 35),Z6228,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2817,Z7245,Z2817,Z2817⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨Z2182,Z6486,Z2182,Z2182⟩,⟨Z2979,Z7559,Z2979,Z2979⟩⟩,⟨⟨Z768,(R Z4682 u124 124),Z768,Z768⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6729,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,(R (R Z4853 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u108 Z1855 108),Z6090,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2673 84),Z6993,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z291,Z3857,Z291,Z291⟩,⟨Z1231,(R Z5190 u124 124),Z1231,Z1231⟩,⟨Z2044,Z6284,Z2044,Z2044⟩,⟨Z2850,Z7307,Z2850,Z2850⟩⟩,⟨⟨Z554,Z4380,Z554,Z554⟩,⟨Z1400,Z5549,Z1400,Z1400⟩,⟨(R u108 Z2279 108),Z6540,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3015,Z7695,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5798,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6774,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,(R (R Z4872 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z7085,Z2756,Z2756⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3992 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1299 93),Z5266,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨Z2876,Z7356,Z2876,Z2876⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4472,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1425 12),(R Z5635 u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2317 109),Z6616,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,Z7804,Z3061,Z3061⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4780 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u127 127),Z5960,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2523 49),Z6845,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1160,Z1160⟩,⟨Z1960,Z6186,Z1960,Z1960⟩,⟨Z2780,Z7146,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R Z5423 u103 103),Z1345,Z1345⟩,⟨(R Z2157 u44 44),Z6442,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),Z7502,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4558 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1484 93),Z5696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6680,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u84 Z1020 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1733 u33 33),Z6006,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2555 113),Z6895,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),(R (R Z4840 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6058,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R Z2626 u99 99),Z6960,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,(R Z5145 u124 124),Z1203,Z1203⟩,⟨(R u35 Z1990 35),Z6246,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2836 u103 103),Z7253,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),Z4334,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1377,Z5490,Z1377,Z1377⟩,⟨(R u35 Z2204 35),Z6502,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2991,Z7621,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z813 80),(R Z4712 u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1506 29),Z5748,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6746,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z4857 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z6102,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2687 49),Z7025,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1238 84),Z5225,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2055 u8 8),Z6354,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2854 64),Z7312,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4390 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,Z5592,Z1408,Z1408⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6552,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3045,Z7710,Z3045,Z3045⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4764 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5832 u103 103) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨Z1142,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1142,Z1142⟩,⟨Z1928,Z6146,Z1928,Z1928⟩,⟨Z2764,Z7091,Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4002 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,Z5275,Z1315,Z1315⟩,⟨(R u45 Z2095 45),Z6410,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2885,Z7375,Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4502 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1435 u20 20),Z5654,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3070 64),Z7810,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4800 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1627 u16 16),Z5968,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z6859,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R (R Z4901 u8 8) u72 72) u124 124),Z1174,Z1174⟩,⟨Z1967,Z6194,Z1967,Z1967⟩,⟨Z2784,Z7161,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z452 65),Z4136,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5439,Z1353,Z1353⟩,⟨(R Z2162 u44 44),Z6454,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,Z7512,Z2942,Z2942⟩⟩,⟨⟨Z715,Z4584,Z715,Z715⟩,⟨(R u93 Z1488 93),Z5713,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6690,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1737 u33 33),Z6014,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,Z6904,Z2575,Z2575⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1822 35),Z6070,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2652 u20 20),Z6976,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z256,Z3825,Z256,Z256⟩,⟨(R (R Z1222 u8 8) u20 20),Z5158,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨Z2840,Z7267,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1385,Z5522,Z1385,Z1385⟩,⟨(R u108 Z2219 108),Z6514,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2996 u124 124),Z7637,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4751 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5766 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6758,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4863 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1863,Z6113,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7054,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3880,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5244 u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2070,Z6370,Z2070,Z2070⟩,⟨(R u64 Z2858 64),Z7330,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4414,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1412,Z5602,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6560,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z7743,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4772 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5866 u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z6829,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R (R Z4885 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨Z2771,Z7110,Z2771,Z2771⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4016 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,(R Z5295 u124 124),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2890 u128 128),Z7393,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5661,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4804 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u80 Z1646 80),Z5982,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2531 49),Z6871,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3758,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1184,(R Z5112 u124 124),Z1184,Z1184⟩,⟨Z1971,Z6210,Z1971,Z1971⟩,⟨(R u63 Z2795 63),Z7203,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z466,Z4194,Z466,Z466⟩,⟨Z1357,(R Z5461 u124 124),Z1357,Z1357⟩,⟨Z2171,Z6470,Z2171,Z2171⟩,⟨Z2958,Z7523,Z2958,Z2958⟩⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z5719,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6702,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u84 Z1028 84),(R (R Z4826 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1759,Z6022,Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z6911,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1033 84),(R (R Z4831 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u35 Z1770 35),Z6038,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6930,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,(R Z5124 u124 124),Z1194,Z1194⟩,⟨Z1976,Z6220,Z1976,Z1976⟩,⟨(R u63 Z2805 63),Z7219,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z478,Z4246,Z478,Z478⟩,⟨Z1364,Z5469,Z1364,Z1364⟩,⟨(R u108 Z2177 108),Z6480,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2968,Z7543,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z757 80),(R Z4662 u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),(R Z5735 u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6717,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z4850 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1831,Z6084,Z1831,Z1831⟩,⟨(R u84 Z2664 84),Z6987,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z281,Z3849,Z281,Z281⟩,⟨(R (R Z1227 u8 8) u20 20),Z5179,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2036,Z6276,Z2036,Z2036⟩,⟨Z2847,Z7281,Z2847,Z2847⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨Z1394,Z5538,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6526,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3006 63),Z7680,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4757 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5784,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6768,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,(R (R Z4869 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u45 Z1886 45),Z6124,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2742,Z7082,Z2742,Z2742⟩⟩,⟨⟨Z320,(R (R Z3980 u8 8) u72 72),Z320,Z320⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6386,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2870,Z7347,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z579 12),Z4450,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),Z5610,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),Z6610,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z7757,Z3056,Z3056⟩⟩,⟨⟨Z927,(R (R Z4777 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1154,Z1154⟩,⟨Z1950,Z6178,Z1950,Z1950⟩,⟨Z2776,Z7129,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4033 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1337,(R Z5310 u124 124),Z1337,Z1337⟩,⟨Z2145,Z6436,Z2145,Z2145⟩,⟨(R Z2916 u61 61),Z7493,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z694 u16 16),Z4548,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z5691,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3202⟩,⟨⟨(R u84 Z1017 84),(R (R Z4809 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),(R (R Z4836 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6052,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2612 113),Z6951,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R Z5135 u124 124),Z1198,Z1198⟩,⟨(R u35 Z1984 35),Z6238,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2820,Z7246,Z2820,Z2820⟩⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨Z1369,(R Z5478 u124 124),Z1369,Z1369⟩,⟨Z2187,Z6488,Z2187,Z2187⟩,⟨Z2982,Z7570,Z2982,Z2982⟩⟩,⟨⟨Z776,Z4686,Z776,Z776⟩,⟨(R u29 Z1502 29),(R Z5744 u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6732,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R (R Z4854 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1856,Z6092,Z1856,Z1856⟩,⟨(R Z2675 u124 124),Z7010,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u84 Z1232 84),Z5208,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2052 u8 8),Z6286,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u64 Z2851 64),Z7308,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z555,Z4384,Z555,Z555⟩,⟨Z1402,Z5568,Z1402,Z1402⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6546,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u63 Z3018 63),Z7706,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z883,(R (R Z4761 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1536 93),(R Z5819 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z6132,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z7087,Z2757,Z2757⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z3994 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1304,Z5270,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6404,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z7360,Z2878,Z2878⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4476,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1426,Z5641,Z1426,Z1426⟩,⟨(R u109 Z2319 109),Z6618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3063 64),Z7805,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4781 u8 8) u72 72) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6846,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R (R Z4896 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨Z2781,Z7148,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5433,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6444,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z7504,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4560 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1485 93),(R Z5702 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6681,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u84 Z1021 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1734 u33 33),Z6008,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2556 113),Z6899,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2628,Z6965,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3818,Z244,Z244⟩,⟨Z1205,Z5146,Z1205,Z1205⟩,⟨(R u35 Z1994 35),Z6248,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7254,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),Z4336,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1380,Z5504,Z1380,Z1380⟩,⟨(R u35 Z2209 35),Z6504,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R Z2993 u124 124),Z7625,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4714,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),(R Z5750 u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6753,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z4859 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1860,Z6104,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7029,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1240 84),(R Z5227 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2056 u8 8),Z6358,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2855 64),Z7314,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4392 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1409,(R Z5595 u124 124),Z1409,Z1409⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6554,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7721,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4765 u8 8) u72 72) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5839,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6818,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z1143,(R (R (R (R Z4880 u8 8) u72 72) u103 103) u124 124),Z1143,Z1143⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨Z2768,Z7092,Z2768,Z2768⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4006 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z5281,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2887 u128 128),Z7385,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4504 u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5656,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3076 u44 44),Z7815,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4801 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1638 80),Z5974,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2528 49),Z6860,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,Z5069,Z1177,Z1177⟩,⟨Z1968,Z6196,Z1968,Z1968⟩,⟨Z2785,Z7165,Z2785,Z2785⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨Z1354,(R Z5440 u124 124),Z1354,Z1354⟩,⟨(R u108 Z2164 108),Z6456,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2946,Z7514,Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z4590 u103 103),Z722,Z722⟩,⟨(R u93 Z1489 93),(R Z5714 u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u84 Z1025 84),(R (R Z4822 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1749,Z6016,Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6906,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 Z1824 35),Z6072,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2653 u20 20),Z6979,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨(R Z1223 u20 20),(R Z5168 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨Z2841,Z7268,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z518 12),Z4354,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1388,Z5526,Z1388,Z1388⟩,⟨(R u108 Z2222 108),Z6516,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2997,Z7638,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4753 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5770,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6759,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z4864 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u108 Z1864 108),Z6114,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2720 113),Z7057,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨Z2073,Z6372,Z2073,Z2073⟩,⟨Z2859,Z7332,Z2859,Z2859⟩⟩,⟨⟨Z564,Z4416,Z564,Z564⟩,⟨Z1413,Z5604,Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6562,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7744,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4773 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5869 u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z6831,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3708,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1147,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1147,Z1147⟩,⟨Z1943,Z6158,Z1943,Z1943⟩,⟨Z2772,Z7116,Z2772,Z2772⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1329,Z5299,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2891 u128 128),Z7395,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4540,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5666,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2328 109),Z6662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7846,Z3158,Z3158⟩⟩,⟨⟨Z979,(R (R (R Z4805 u8 8) u72 72) u103 103),Z979,Z979⟩,⟨(R u80 Z1649 80),Z5984,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2532 49),Z6872,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3759,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1187,Z5116,Z1187,Z1187⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨(R u63 Z2796 63),Z7204,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4196,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R u108 Z2173 108),Z6472,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2959,Z7525,Z2959,Z2959⟩⟩,⟨⟨(R Z747 u16 16),(R Z4636 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5721,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6704,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u84 Z1029 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1760,Z6024,Z1760,Z1760⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6918,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u35 Z1773 35),Z6040,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2602 113),Z6946,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z218,Z3794,Z218,Z218⟩,⟨Z1195,Z5125,Z1195,Z1195⟩,⟨(R u35 Z1978 35),Z6222,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u63 Z2807 63),Z7230,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z491,Z4313,Z491,Z491⟩,⟨Z1365,Z5471,Z1365,Z1365⟩,⟨(R u108 Z2178 108),Z6482,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2970,Z7544,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z758 80),(R Z4664 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),Z5736,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z6723,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨Z1834,Z6086,Z1834,Z1834⟩,⟨Z2666,Z6989,Z2666,Z2666⟩⟩,⟨⟨Z282,Z3854,Z282,Z282⟩,⟨(R u84 Z1228 84),(R Z5180 u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2038,Z6278,Z2038,Z2038⟩,⟨(R u64 Z2848 64),Z7285,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z550,Z4370,Z550,Z550⟩,⟨Z1395,Z5540,Z1395,Z1395⟩,⟨(R u108 Z2270 108),Z6528,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3009,Z7689,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4758 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5786 u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z6771,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R (R Z4870 u8 8) u72 72),Z1133,Z1133⟩,⟨(R Z1894 u33 33),Z6126,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2748,Z7083,Z2748,Z2748⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3982 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5264,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6390,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2872,Z7351,Z2872,Z2872⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4458 u124 124),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1420,Z5615,Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z6612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3057 64),Z7761,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z934,(R (R Z4778 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5956,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6842,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3716,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1155,(R (R Z4892 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1956,Z6182,Z1956,Z1956⟩,⟨Z2777,Z7133,Z2777,Z2777⟩⟩,⟨⟨Z429,(R (R Z4034 u8 8) u72 72),Z429,Z429⟩,⟨Z1342,Z5419,Z1342,Z1342⟩,⟨Z2154,Z6438,Z2154,Z2154⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4553,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),Z5694,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6890,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6054,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2614 113),Z6953,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z5141,Z1199,Z1199⟩,⟨Z1987,Z6242,Z1987,Z1987⟩,⟨(R (R Z2834 u103 103) u127 127),Z7249,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4330,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1370,Z5479,Z1370,Z1370⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨Z2989,Z7608,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z806 80),(R Z4698 u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1503 29),Z5745,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6738,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z4855 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1857,Z6094,Z1857,Z1857⟩,⟨Z2681,Z7013,Z2681,Z2681⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R u84 Z1234 84),Z5213,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2053 u8 8),Z6288,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2852,Z7309,Z2852,Z2852⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨Z1406,(R Z5569 u124 124),Z1406,Z1406⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6548,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3023,Z7707,Z3023,Z3023⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4762 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,(R (R Z5820 u103 103) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R (R Z4874 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨Z2762,Z7089,Z2762,Z2762⟩⟩,⟨⟨Z340,(R (R Z3996 u8 8) u72 72),Z340,Z340⟩,⟨Z1307,Z5273,Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z6406,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2879,Z7371,Z2879,Z2879⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u12 Z1429 12),Z5648,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3065 64),Z7806,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4782 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1613 64),Z5964,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R (R Z4898 u8 8) u72 72) u124 124),Z1167,Z1167⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨Z2782,Z7150,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4042 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5434,Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6450,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),Z7506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4568,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),(R Z5705 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6682,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1735 u33 33),Z6010,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2557 113),Z6901,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4842 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u35 Z1819 35),Z6062,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2650 u20 20),Z6971,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z1210,Z5148,Z1210,Z1210⟩,⟨(R u35 Z1995 35),Z6252,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7255,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z510,(R Z4338 u103 103),Z510,Z510⟩,⟨Z1383,(R Z5518 u124 124),Z1383,Z1383⟩,⟨(R Z2212 u44 44),Z6510,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2994 u124 124),Z7633,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4722 u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5753 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6754,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1111,Z1111⟩,⟨(R u108 Z1861 108),Z6106,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2713 113),Z7039,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3878,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1242,Z5236,Z1242,Z1242⟩,⟨Z2067,Z6362,Z2067,Z2067⟩,⟨Z2856,Z7318,Z2856,Z2856⟩⟩,⟨⟨(R Z561 u76 76),Z4408,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1410,Z5599,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6556,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7725,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z908,(R (R Z4766 u8 8) u72 72),Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5847 u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2512 113),Z6819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3365⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1144,Z1144⟩,⟨Z1936,Z6150,Z1936,Z1936⟩,⟨Z2769,Z7093,Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4008 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,(R Z5288 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6418,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u128 128),Z7386,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4506,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1441 84),Z5657,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4802 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u80 Z1640 80),Z5978,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2529 49),Z6861,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3741,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨Z2786,Z7186,Z2786,Z2786⟩⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u108 Z2165 108),Z6462,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2953,Z7516,Z2953,Z2953⟩⟩,⟨⟨Z724,Z4608,Z724,Z724⟩,⟨(R u93 Z1490 93),Z5715,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6694,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,Z6018,Z1751,Z1751⟩,⟨(R u49 Z2577 49),Z6907,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 Z1825 35),Z6078,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2654 u20 20),Z6982,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z268 u8 8),Z3837,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5174,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2031,Z6270,Z2031,Z2031⟩,⟨Z2844,Z7269,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z519 12),(R Z4358 u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1389,Z5528,Z1389,Z1389⟩,⟨(R u108 Z2225 108),Z6518,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2998 u124 124),Z7644,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4754 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5772,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6762,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1120,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1120,Z1120⟩,⟨(R Z1867 u99 99),Z6118,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2726 113),Z7060,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z314,Z3885,Z314,Z314⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2077 u103 103),Z6378,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u64 Z2860 64),Z7335,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4422,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1414,(R Z5605 u124 124),Z1414,Z1414⟩,⟨(R u45 Z2308 45),Z6564,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3051 u127 127),Z7745,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4774 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),Z5874,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6833,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R Z4887 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1945,Z6162,Z1945,Z1945⟩,⟨Z2773,Z7120,Z2773,Z2773⟩⟩,⟨⟨Z406,(R (R (R Z4020 u8 8) u72 72) u103 103),Z406,Z406⟩,⟨Z1330,(R Z5300 u124 124),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z6430,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2892 u128 128),Z7489,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z671,(R Z4542 u124 124),Z671,Z671⟩,⟨(R u29 Z1468 29),Z5668,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3169 64)⟩,⟨⟨Z980,(R (R Z4806 u8 8) u72 72),Z980,Z980⟩,⟨(R Z1654 u128 128),Z5986,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2549 113),Z6875,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3763,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1190,Z5117,Z1190,Z1190⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨Z2797,Z7207,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z472 12),Z4202,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1359,(R Z5465 u103 103),Z1359,Z1359⟩,⟨(R u108 Z2174 108),Z6474,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2962,Z7540,Z2962,Z2962⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4640 u103 103) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5728 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6713,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u84 Z1030 84),(R (R Z4828 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z6921,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32653 ok32653)
