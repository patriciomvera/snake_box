import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s24890 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 116553870327875) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 954862082686828596) (lf 11611234443) (lf 11611234443)) (node (lf 12544200349672429731860) (lf 129752774836272) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 860249) (lf 101165136936982) (lf 860249) (lf 860249))) (node (node (lf 11476770955) (lf 1080962877084827676) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 138553499156556) (lf 16308920467) (lf 16308920467)) (node (lf 123159866671304) (lf 1130537662727225452) (lf 123159866671304) (lf 123159866671304)) (node (lf 3391789) (lf 891803992664358950) (lf 3391789) (lf 3391789))) (node (node (lf 954862087049461892) (lf 1135017067863932958) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 1071941932593037320) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 1062924286098538504) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 134148204068944) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 1008906383632285740) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 738675561106538518) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503516619794991923246) (lf 891813890819145742) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 131952670957608))) (node (node (node (lf 1409359877) (lf 123159664312387) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1008916279908171830) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 138004682702958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9408965512754617893054) (lf 9076861016248450646038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11610988677) (lf 1144026466007744540) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025301) (lf 16913399886) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 8707493781512778776584) (lf 1728715) (lf 1728715)) (node (lf 3506487) (lf 108858631045168) (lf 3506487) (lf 3506487))) (node (node (lf 118209782210711) (lf 1080981568916996126) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 138001058463756) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 666609713886167052) (lf 7047274567) (lf 7047274567)) (lf 810733699330375708)) (node (node (lf 125906229502117) (lf 1008923975818592300) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1130538756467507222) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974510) (lf 7969669061156398088212) (lf 1974510) (lf 1974510)) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 17047716003) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 139653010604086) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415303) (lf 1098987171132375110) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457291) (lf 1098968476816900132) (lf 3457291) (lf 3457291))) (node (node (lf 9961593105864873598982) (lf 139654889439260) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107957927) (lf 139654084608086) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 828752500516749320) (lf 16980353229) (lf 16980353229)) (node (lf 3293511) (lf 108863999836230) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 1008901985317273640) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1130493675953225742) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 101164465848332) (lf 7449976939) (lf 7449976939)) (lf 139648916750364)) (node (node (lf 100616656707719) (lf 1080963977804431406) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124504285601153036) (lf 1107975678689460260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 134706483601589) (lf 101165002522644) (lf 134706483601589) (lf 134706483601589)) (lf 123157383241780))) (node (node (node (lf 13355901063) (lf 7379472334386467536924) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 131956429357128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401685) (lf 1062968269717995608) (lf 5973401685) (lf 5973401685)) (node (lf 3359007) (lf 1107975676206120996) (lf 3359007) (lf 3359007))) (node (node (lf 14161207443) (lf 1008901984646184990) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974313) (lf 747682759421771784) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709958095064) (lf 74772159791112) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539287) (lf 972886378143219782) (lf 3539287) (lf 3539287))) (node (node (lf 14832345229) (lf 1080981569588084776) (lf 14832345229) (lf 14832345229)) (node (lf 15369674957) (lf 1130538755930636302) (lf 15369674957) (lf 15369674957)) (node (lf 139104396091621) (lf 828752500919402510) (lf 139104396091621) (lf 139104396091621)) (lf 963859941058854942)) (node (node (lf 57727112241161) (lf 131956429144110) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513254010252525640) (lf 1130534359494672422) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140204310192311) (lf 738672805482364950) (lf 140204310192311) (lf 140204310192311)) (lf 954873077803057219)))) (node (node (node (node (lf 1138821) (lf 16106766371) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 139650056962100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262711230484) (lf 134150821412912) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2056435) (lf 7969885235038023893014) (lf 2056435) (lf 2056435))) (node (node (lf 13624500363) (lf 1008906382558543900) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 139654889832524) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007711) (lf 1130538762238869612) (lf 1007711) (lf 1007711)) (node (lf 3506479) (lf 8781623047872106397734) (lf 3506479) (lf 3506479))) (node (node (lf 5838659603) (lf 1080976071358775326) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 1107970729612066824) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 8707836055084459556872) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1108019656671526992) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1080973873275011116) (lf 1400995) (lf 1400995)) (node (lf 126457260597382) (lf 101165472858134) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507192058031) (lf 972855590743834638) (lf 132507192058031) (lf 132507192058031)) (lf 810742501865848876))) (node (node (node (lf 2483200005) (lf 138552827101251) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 7896125297933001785398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254295) (lf 135252279255158) (lf 65426915254295) (lf 65426915254295)) (node (lf 3293443) (lf 747687703466000420) (lf 3293443) (lf 3293443))) (node (node (lf 13758734477) (lf 139648446349340) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 1080981572540874836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 7305577260705321746440) (lf 1663131) (lf 1663131)) (node (lf 3473723) (lf 118753162035248) (lf 3473723) (lf 3473723))) (node (node (lf 963870386419851410) (lf 138553498779678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058205) (lf 972862741059141644) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 6125057699778824273932) (lf 7986798663) (lf 7986798663)) (lf 918820090991370268)) (node (node (lf 8412490009117514285188) (lf 131956429127724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502125705) (lf 137999715532836) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577896691) (lf 7305649324896429572116) (lf 16577896691) (lf 16577896691)) (lf 954858784151855150))) (node (node (node (lf 4764852231) (lf 7379409283991684235292) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 1135019269705793608) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211661586583) (lf 118757658394704) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 101166076461092) (lf 3211535) (lf 3211535))) (node (node (lf 783713206178758790) (lf 1008898686111252510) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505339063) (lf 17047716064) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 738665112659066888) (lf 1826911) (lf 1826911)) (node (lf 3359055) (lf 12348883024) (lf 3359055) (lf 3359055))) (node (node (lf 1286299) (lf 1135006073418580008) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 891797947900542990) (lf 12819226783) (lf 12819226783)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819)) (lf 774706001822973982)) (node (node (lf 127005875364007) (lf 1080973873409228846) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611405) (lf 138001058676774) (lf 15906611405) (lf 15906611405)) (node (lf 1135041812513980628) (lf 1098979474081218580) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 139650057658420))) (node (node (node (lf 4899020807) (lf 1008900885000323100) (lf 4899020807) (lf 4899020807)) (node (lf 26941189365801) (lf 139654084493384) (lf 26941189365801) (lf 26941189365801)) (node (lf 729175) (lf 1130537661385048152) (lf 729175) (lf 729175)) (node (lf 3490079) (lf 1071946878650482724) (lf 3490079) (lf 3490079))) (node (node (lf 5704491029) (lf 7822230222052832739358) (lf 5704491029) (lf 5704491029)) (node (lf 12416614568) (lf 101165472743432) (lf 12416614568) (lf 12416614568)) (node (lf 106994141370981130044981282) (lf 101164197216264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195235) (lf 1098987168515031110) (lf 3195235) (lf 3195235))) (node (node (lf 1302559) (lf 138554572603432) (lf 1302559) (lf 1302559)) (node (lf 116561924391044) (lf 81372115238932) (lf 116561924391044) (lf 116561924391044)) (node (lf 139104396091565) (lf 738668411193950222) (lf 139104396091565) (lf 139104396091565)) (lf 131952335372318)) (node (node (lf 57727649128457) (lf 139654084280366) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280234678) (lf 7969732112650693017622) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 131954817695811)))) (node (node (node (node (lf 1204359) (lf 123159530725460) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1080981570393391156) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319253) (lf 138001998348358) (lf 134704470319253) (lf 134704470319253)) (node (lf 1139548161054572732) (lf 1062931982679932950) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 24740957888517) (lf 7896107269240841109532) (lf 24740957888517) (lf 24740957888517)) (node (lf 11363716799950764670996) (lf 139652204494926) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810643) (lf 1108019659154571380) (lf 1810643) (lf 1810643)) (node (lf 3375413) (lf 108863999754288) (lf 3375413) (lf 3375413))) (node (node (lf 5838921751) (lf 131951999172638) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 1130484879725854732) (lf 1400987) (lf 1400987)) (node (lf 1941733) (lf 1107960283043528712) (lf 1941733) (lf 1941733)) (node (lf 734173611149213724) (lf 1108004263508639832) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 88255274378863047984037892) (lf 1080976072298299436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 85222218137622) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144046262788374758) (lf 1062927584633618446) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 954857689941966892))) (node (node (node (lf 11074117765) (lf 16107962531) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 963870381587415094) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 972886381565771846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 9076545771971115532324) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980775231620) (lf 1008923974744850460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 139653010849876) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 675614714117668872) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 118754235842608) (lf 3375425) (lf 3375425))) (node (node (lf 1543675913) (lf 139654889455646) (lf 1543675913) (lf 1543675913)) (node (lf 16980091037) (lf 1071941932861472780) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 738667310071709708) (lf 16040911047) (lf 16040911047)) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 139654084263980) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 90170356006948) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 8781388850795878055956) (lf 16577880243) (lf 16577880243)) (lf 123156979802158))) (node (node (node (lf 9597689991) (lf 1134993977985187868) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 139651399139400) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 129752774836304) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 891802893152731172) (lf 3424537) (lf 3424537))) (node (node (lf 1155209) (lf 7379472335485979164702) (lf 1155209) (lf 1155209)) (node (lf 135801968418983) (lf 118757658681432) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101321431) (lf 747672308155727880) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 130854232637544) (lf 3244369) (lf 3244369))) (node (node (lf 1286173) (lf 7896107275837910876200) (lf 1286173) (lf 1286173)) (node (lf 175926021685296) (lf 972862741193359374) (lf 175926021685296) (lf 175926021685296)) (node (lf 1941613) (lf 8707836057283482812428) (lf 1941613) (lf 1941613)) (lf 810734798842003486)) (node (node (lf 8486322021408760414342) (lf 963865983540903982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 137999850012710) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041811574325428) (lf 1062930883168305172) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 123157517459510))) (node (node (node (lf 13490004103) (lf 7379481341585722294300) (lf 13490004103) (lf 13490004103)) (node (lf 1369121227842879528) (lf 7896161338824648720460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 729161) (lf 138004547862632) (lf 729161) (lf 729161)) (node (lf 3227941) (lf 101166210220070) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 7379517371482252951582) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 85221278613512) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 891787498379329544) (lf 1876131) (lf 1876131)) (node (lf 3228009) (lf 9076897071433748742214) (lf 3228009) (lf 3228009))) (node (node (lf 10551960982613777399822) (lf 783720898397323308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1130512368053829652) (lf 1630279) (lf 1630279)) (node (lf 130307497500845) (lf 747675606690611214) (lf 130307497500845) (lf 130307497500845)) (lf 139648916766750)) (node (node (lf 101716168319113) (lf 7527172400960118521908) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916691) (lf 108862053597232) (lf 14295916691) (lf 14295916691)) (node (lf 7986913385) (lf 8781397859094644441110) (lf 7986913385) (lf 7986913385)) (lf 954875276826345539)))) (node (node (node (node (lf 1335443) (lf 138552693514324) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 139653010587700) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771093) (lf 12349038696) (lf 134704738771093) (lf 134704738771093)) (node (lf 1148555360443678942) (lf 9076770944255903072278) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10537246859) (lf 1144024266984456220) (lf 10537246859) (lf 10537246859)) (node (lf 103916265447573) (lf 139652338729038) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 6051162634893771505672) (lf 1827027) (lf 1827027)) (node (lf 3522869) (lf 129754720993328) (lf 3522869) (lf 3522869))) (node (node (lf 118208171532435) (lf 1080980469405351966) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 1130494775330652172) (lf 1548349) (lf 1548349)) (node (lf 1876133) (lf 7969633027961332547596) (lf 1876133) (lf 1876133)) (node (lf 774704902311346204) (lf 9076870070726705397868) (lf 774704902311346204) (lf 774704902311346204))) (node (node (lf 125905692598437) (lf 139649520091180) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 1071941933532561430) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712696983726) (lf 9076861011850404134926) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 123156846370860))) (node (node (node (lf 1351813) (lf 17047486627) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 1008923976489680950) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748119) (lf 1062958374113345606) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 972867685371478052) (lf 3211529) (lf 3211529))) (node (node (lf 43433863667727) (lf 138553498763292) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437260579116744491030) (lf 131956429471830) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101304989) (lf 675614717875765256) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 129749620686896) (lf 3547567) (lf 3547567))) (node (node (lf 153933104447496) (lf 1144008874626744360) (lf 153933104447496) (lf 153933104447496)) (node (lf 516143) (lf 1107970729880502284) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 891789696731316236) (lf 15503777959) (lf 15503777959)) (lf 131952335355932)) (node (node (lf 88859811120685952352403462) (lf 7379517380278345973806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 137999715991588) (lf 1679437) (lf 1679437)) (node (lf 7852564533) (lf 972858889278455828) (lf 7852564533) (lf 7852564533)) (lf 918833290969448500))) (node (node (node (lf 10134610055) (lf 1080956280014962716) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 1008923977697640520) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076770979996205891734) (lf 138005084799056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440925) (lf 972867685371740196) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 1080958479172468766) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 698139315229851656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038111) (lf 7969741112153366380552) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 1062958370958999622) (lf 3359063) (lf 3359063))) (node (node (lf 10478164998020038606860) (lf 138549740027944) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295867593) (lf 1071941932995690510) (lf 14295867593) (lf 14295867593)) (node (lf 132507057873069) (lf 6051207674188580175886) (lf 132507057873069) (lf 132507057873069)) (lf 918823944785068062)) (node (node (lf 22542605918217) (lf 1080980470479093806) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197523471) (lf 137999850209318) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310421687) (lf 9003074038853966594068) (lf 140204310421687) (lf 140204310421687)) (lf 139650191876150))) (node (node (node (lf 900812293645844612) (lf 1144009973333082140) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148170899) (lf 1080981572004003916) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 138005084799080) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 91266444820518) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 1080963976730689566) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 85221278810120) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 9002902895471056437256) (lf 1990891) (lf 1990891)) (node (lf 3195245) (lf 1098997064119550032) (lf 3195245) (lf 3195245))) (node (node (lf 1302685) (lf 1008905284120641580) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 1062934734143586324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298226494919463764140) (lf 972855590743572494) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918826693899681832)) (node (node (lf 101166412513416) (lf 1144024268595068980) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089988771796639890) (lf 118757658394672) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986815065) (lf 972859988790083606) (lf 7986815065) (lf 7986815065)) (lf 123158993141827))))) (node (node (node (node (node (lf 90119) (lf 117658683621454) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 123157382545460) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 138004547862576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862825560) (lf 1062950677196406806) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 13624254603) (lf 1144013271868014620) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 139653010784332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 1108015258624950299) (lf 778333) (lf 778333)) (node (lf 3457325) (lf 972868784883367974) (lf 3457325) (lf 3457325))) (node (node (lf 954862087519248516) (lf 1144024267118673950) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 1130534357481406472) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 1098953083654373384) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 135247849914448) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 7527172396562072010796) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 747682760361295894) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203907735787) (lf 891790796914212878) (lf 140203907735787) (lf 140203907735787)) (lf 138549740724264))) (node (node (node (lf 2483101701) (lf 131955757965398) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1080973873946099766) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 134152767889524) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 747687701318516772) (lf 3195139) (lf 3195139))) (node (node (lf 13758472325) (lf 954848888547295260) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 17047617614) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403)) (node (lf 3359035) (lf 1062958370958917680) (lf 3359035) (lf 3359035))) (node (node (lf 118209782145159) (lf 1135024764445442078) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 891797947766325260) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 7969660049559096819724) (lf 7047274535) (lf 7047274535)) (lf 819744752848519196)) (node (node (lf 125905692565637) (lf 1080981569856520236) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 747687708499165220) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974508) (lf 8781325800401094754324) (lf 1974508) (lf 1974508)) (lf 900815587818102830))) (node (node (node (lf 4764803079) (lf 17047715907) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 138554572718134) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 1130537660177088582) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 1107975676205858852) (lf 3195149) (lf 3195149))) (node (node (lf 11745222795) (lf 6346436652957855711262) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 139654889914454) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832738461) (lf 7305649318299359805448) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 972886383511928902) (lf 3342663) (lf 3342663))) (node (node (lf 237595) (lf 1080959579355201576) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 747682759824424974) (lf 12819292335) (lf 12819292335)) (node (lf 109412288176133265261412394) (lf 1062950676525318156) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 139648446259228)) (node (node (lf 127005875314855) (lf 900815588220796974) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906480331) (lf 91269867372582) (lf 15906480331) (lf 15906480331)) (node (lf 139104664461525) (lf 972878684514615316) (lf 139104664461525) (lf 139104664461525)) (lf 123157382455348))) (node (node (node (lf 13356032135) (lf 774704903049543708) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 138553499123784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401685) (lf 1130533263338471512) (lf 5973401685) (lf 5973401685)) (node (lf 3408159) (lf 972867686445547556) (lf 3408159) (lf 3408159))) (node (node (lf 7748434236364146507923) (lf 1080959578684112926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040857256) (lf 1130494775062216712) (lf 101717040857256) (lf 101717040857256)) (node (lf 843877) (lf 972852292208689160) (lf 843877) (lf 843877)) (node (lf 3539291) (lf 8781623065464292442182) (lf 3539291) (lf 3539291))) (node (node (lf 14832607389) (lf 131956429094952) (lf 14832607389) (lf 14832607389)) (node (lf 14295867525) (lf 738675560972320788) (lf 14295867525) (lf 14295867525)) (node (lf 132507057823949) (lf 7305649321597894688782) (lf 132507057823949) (lf 132507057823949)) (lf 963857187447791646)) (node (node (lf 26940786647049) (lf 138553498910766) (lf 26940786647049) (lf 26940786647049)) (node (lf 184723389923400) (lf 1098969578946330662) (lf 184723389923400) (lf 184723389923400)) (node (lf 135805189939383) (lf 828752501456273430) (lf 135805189939383) (lf 135805189939383)) (lf 963880277192015939)))) (node (node (node (node (lf 1204357) (lf 16912072771) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1008922876843819060) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 138005084799024) (lf 14564368595) (lf 14564368595)) (node (lf 2056427) (lf 891795196571336726) (lf 2056427) (lf 2056427))) (node (node (lf 7453250302387237781643) (lf 1080963976596471836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 963886874261880910) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 1130537662861443182) (lf 680011) (lf 680011)) (node (lf 3178801) (lf 1062940778773151782) (lf 3178801) (lf 3178801))) (node (node (lf 3691241495) (lf 1144026466141962270) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 1130538755527983112) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 8781623031379431981064) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1062968266563846232) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1135017068803457068) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789254) (lf 101165137092630) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203907735727) (lf 78072305549326) (lf 140203907735727) (lf 140203907735727)) (lf 819749701120606252))) (node (node (node (lf 9463472261) (lf 139652339359830) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 1008918478931460150) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 138005219573878) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 7969741127546529169444) (lf 3326211) (lf 3326211))) (node (node (lf 95118293049477) (lf 1008922875233206300) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1144031967324061780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 666607517010395144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506491) (lf 6979977264) (lf 3506491) (lf 3506491))) (node (node (lf 963870385950048390) (lf 139653010407454) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 85221547245580) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 738667307924226060) (lf 7986798631) (lf 7986798631)) (lf 85767142006812)) (node (node (lf 8412526037914533249156) (lf 138553498894380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270217) (lf 101166076878884) (lf 14564270217) (lf 14564270217)) (node (lf 16443662547) (lf 738671708118220820) (lf 16443662547) (lf 16443662547)) (lf 963865988708352046))) (node (node (node (lf 2617434119) (lf 7822131141761518780444) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 1144026468960534600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653068487) (lf 138003205521488) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 1062950678135930916) (lf 3244303) (lf 3244303))) (node (node (lf 9597722761) (lf 1080956280149180446) (lf 9597722761) (lf 9597722761)) (node (lf 101717107859607) (lf 17047716080) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054863) (lf 8707601867903835865096) (lf 6376054863) (lf 6376054863)) (node (lf 3457359) (lf 134152767570000) (lf 3457359) (lf 3457359))) (node (node (lf 1302683) (lf 7896026211044618059816) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 1130512367651176462) (lf 17114325167) (lf 17114325167)) (node (lf 16040943787) (lf 972854491232206860) (lf 16040943787) (lf 16040943787)) (lf 783715955963707422)) (node (node (lf 6715398561535624495238) (lf 1135017068937674798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832738445) (lf 891803996086911014) (lf 14832738445) (lf 14832738445)) (node (lf 1135041812513980596) (lf 891794095449096212) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 139650056871988))) (node (node (node (lf 4899282953) (lf 1080958479038251036) (lf 4899282953) (lf 4899282953)) (node (lf 3288719405) (lf 139654889799752) (lf 3288719405) (lf 3288719405)) (node (lf 5973385289) (lf 1108004265991782488) (lf 5973385289) (lf 5973385289)) (node (lf 3522847) (lf 1098968476817358884) (lf 3522847) (lf 3522847))) (node (node (lf 5704687637) (lf 1008905283181117470) (lf 5704687637) (lf 5704687637)) (node (lf 499763) (lf 138001058430984) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 101164197412872) (lf 1892581) (lf 1892581)) (node (lf 3342691) (lf 1107994367903989830) (lf 3342691) (lf 3342691))) (node (node (lf 10551816850382935736334) (lf 139654084231208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125358017413252) (lf 137998641790996) (lf 125358017413252) (lf 125358017413252)) (node (lf 132507057627309) (lf 8781388847497343172622) (lf 132507057627309) (lf 132507057627309)) (lf 131951999082526)) (node (node (lf 101716168335525) (lf 139654889586734) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839151123) (lf 12349300784) (lf 5839151123) (lf 5839151123)) (node (lf 1112522164304265398) (lf 738672809240461334) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 138551887462467)))) (node (node (node (node (lf 1335431) (lf 123159530078275) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 1144031965176578100) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237781) (lf 16845832272) (lf 121510599237781) (lf 121510599237781)) (node (lf 1139548160517701820) (lf 1107967979624726550) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 42334217805837) (lf 1008916278163341340) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 123159664312398) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 1130538762775740532) (lf 1810635) (lf 1810635)) (node (lf 3391797) (lf 12348686384) (lf 3391797) (lf 3391797))) (node (node (lf 47832446984211) (lf 138549068939294) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056363) (lf 698140415009931276) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 9003074032256896827400) (lf 15906676901) (lf 15906676901)) (node (lf 711654507528044572) (lf 9076861052532334362712) (lf 711654507528044572) (lf 711654507528044572))) (node (node (lf 88255274414891845003001860) (lf 123156845674540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 85222218334230) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317913796782) (lf 1071934784022577166) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 954857684640227372))) (node (node (node (lf 1155205) (lf 16107962435) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 138550679552054) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215052822) (lf 1130522267014070342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3547567) (lf 101166076002340) (lf 3547567) (lf 3547567))) (node (node (lf 1171471) (lf 1080981568782778396) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 138554572963924) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 828744803935240200) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 1062968266563715120) (lf 3408193) (lf 3408193))) (node (node (lf 5972877333) (lf 6420241649148895789096) (lf 5972877333) (lf 5972877333)) (node (lf 1135011022027194524) (lf 1130534357749841932) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16040911015) (lf 7969732107153134878732) (lf 16040911015) (lf 16040911015)) (lf 963856087936163868)) (node (node (lf 88858040197222780681601030) (lf 139654889570348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 137999715794980) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 9002749779680795328532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138550143377454))) (node (node (node (lf 10134560903) (lf 1144001177239928860) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 1080980472223924296) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 138004547862608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 8707755005684329529380) (lf 3490073) (lf 3490073))) (node (node (lf 9530605704) (lf 7527046288075924013086) (lf 9530605704) (lf 9530605704)) (node (lf 135801968418967) (lf 129752774959212) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114603743) (lf 828753600028393480) (lf 17114603743) (lf 17114603743)) (node (lf 3391829) (lf 1108015263054217324) (lf 3391829) (lf 3391829))) (node (node (lf 10478020865789331144716) (lf 1080973873006575656) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 85221681463310) (lf 581699) (lf 581699)) (node (lf 13429720636300764741676) (lf 1062926485121990668) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 819744752982736926)) (node (node (lf 8486322024707295297670) (lf 131953072914478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 972868789379727398) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 1062930883168501780) (lf 2023543) (lf 2023543)) (lf 123157516673078))) (node (node (node (lf 11342520453) (lf 783712102304301084) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 1008922878454431820) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 130852286480488) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 891803990382477350) (lf 3309861) (lf 3309861))) (node (node (lf 117110136283283) (lf 7527091324072197799966) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 137997836746760) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351)) (node (lf 3309929) (lf 118754235842640) (lf 3309929) (lf 3309929))) (node (node (lf 10671546511) (lf 1080959579623637036) (lf 10671546511) (lf 10671546511)) (node (lf 47834058006599) (lf 85222083919892) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127393965) (lf 7969741115451901263886) (lf 139104127393965) (lf 139104127393965)) (lf 139648580476958)) (node (node (lf 828755251310133384) (lf 7822320306140008218676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309215443) (lf 138001997414448) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 101165136478230) (lf 7986913369) (lf 7986913369)) (lf 963882481382768716)))) (node (node (node (node (lf 729663413244969092) (lf 138552692867139) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 90671650296583557193433100) (lf 139654084329524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16443482325) (lf 16845832296) (lf 16443482325) (lf 16443482325)) (node (lf 1148555360443678910) (lf 1062931982680129558) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11610988683) (lf 7896125283639350624284) (lf 11610988683) (lf 11610988683)) (node (lf 134702859493557) (lf 16107962446) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827019) (lf 630578717843881992) (lf 1827019) (lf 1827019)) (node (lf 3359031) (lf 130854232637488) (lf 3359031) (lf 3359031))) (node (node (lf 118209782145171) (lf 1135023664933797918) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 85221546786828) (lf 499765) (lf 499765)) (node (lf 1892455) (lf 639588119879991308) (lf 1892455) (lf 1892455)) (node (lf 783715955829489692) (lf 9076897092324469669996) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 125906229469349) (lf 1008922876306948140) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1130534358420930582) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186156) (lf 6124994653782087483412) (lf 16175186156) (lf 16175186156)) (lf 123156845584428))) (node (node (node (lf 1105927) (lf 17047486531) (lf 1105927) (lf 1105927)) (node (lf 34637904994343) (lf 1080981570527608886) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 90166933192740) (lf 3227913) (lf 3227913))) (node (node (lf 9961448981879698046982) (lf 139653010391068) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11437512784544503578646) (lf 138553499238486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 8707538817509052563464) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 130849266532400) (lf 3162439) (lf 3162439))) (node (node (lf 153937533648916) (lf 7379481348182792060968) (lf 153937533648916) (lf 153937533648916)) (node (lf 516127) (lf 1130538755796418572) (lf 516127) (lf 516127)) (node (lf 1108016365720617126) (lf 76971183046668) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131951864864796)) (node (node (lf 100617059377319) (lf 819750794927980590) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140365) (lf 1062939682415673380) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852433461) (lf 1062930883168043028) (lf 7852433461) (lf 7852433461)) (lf 98961281540148))) (node (node (node (lf 11208351879) (lf 1144006674798149660) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1080981571735568456) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 138005219033168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473693) (lf 90166933454884) (lf 3473693) (lf 3473693))) (node (node (lf 12013707411) (lf 1144008873955655710) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 698140414741495816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 747672311913824264) (lf 17114587295) (lf 17114587295)) (node (lf 3408215) (lf 1071965570347958342) (lf 3408215) (lf 3408215))) (node (node (lf 10537312397) (lf 139649251655720) (lf 10537312397) (lf 10537312397)) (node (lf 15369609417) (lf 1130534357884059662) (lf 15369609417) (lf 15369609417)) (node (lf 139104127639757) (lf 828744804337893390) (lf 139104127639757) (lf 139104127639757)) (lf 918821190502998046)) (node (node (lf 57727112241189) (lf 1008923975952810030) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 1062940781927301158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805995245751) (lf 9076861015148939018260) (lf 135805995245751) (lf 135805995245751)) (lf 918844280247222339))) (node (node (node (lf 1006739467) (lf 7379508363183486566428) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 1135024767532449868) (lf 16308936883) (lf 16308936883)) (node (lf 123159866687700) (lf 135250333057128) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 810733704834072708) (lf 1135007172259135518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 137997836943368) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 9076689871766028861448) (lf 1925283) (lf 1925283)) (node (lf 3244397) (lf 1108004263508508752) (lf 3244397) (lf 3244397))) (node (node (lf 1843359) (lf 1144013272941756460) (lf 1843359) (lf 1843359)) (node (lf 98531217821732469624815622) (lf 1130533258775068692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 78072305287182) (lf 1957999) (lf 1957999)) (lf 92369916117032)) (node (node (lf 101166412497032) (lf 7896125296833490157620) (lf 101166412497032) (lf 101166412497032)) (node (lf 1744981) (lf 138003205521456) (lf 1744981) (lf 1744981)) (node (lf 958569) (lf 1107967979624464406) (lf 958569) (lf 958569)) (lf 138552156643404))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653516173379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 131953475567668) (lf 11745452171) (lf 11745452171)) (node (lf 12544308436063486623764) (lf 130852286480432) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 1107986673470193686) (lf 2072827) (lf 2072827))) (node (node (lf 11476787339) (lf 7527091322972686172188) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 138554572898380) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 1108015261108060268) (lf 761939) (lf 761939)) (node (lf 3359023) (lf 91266445082662) (lf 3359023) (lf 3359023))) (node (node (lf 1237015) (lf 7822338308443889827870) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1098963530357309448) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 1107960283043332104) (lf 7852597349) (lf 7852597349)) (node (lf 3424633) (lf 1099008059235991632) (lf 3424633) (lf 3424633))) (node (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 126458200129735) (lf 1130494776001740822) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507192090799) (lf 7969885230639977381902) (lf 132507192090799) (lf 132507192090799)) (lf 139649252352040))) (node (node (node (lf 1409392645) (lf 131955757334595) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 1135017069474545718) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426915254343) (lf 138005085356148) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 11611119757) (lf 131951864954908) (lf 11611119757) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 17047715918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 6051198663690790535176) (lf 1728667) (lf 1728667)) (node (lf 3391803) (lf 1071965570347876400) (lf 3391803) (lf 3391803))) (node (node (lf 819742003734659206) (lf 1144031963700183070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 85221547048972) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 8707529812508821061644) (lf 7449927751) (lf 7449927751)) (lf 819740898585133084)) (node (node (lf 6641602578041397330052) (lf 1135024765384966188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 1130494776941264932) (lf 14564270279) (lf 14564270279)) (node (lf 1990771) (lf 6125057704176870785044) (lf 1990771) (lf 1990771)) (lf 95668451000366))) (node (node (node (lf 1543626759) (lf 6198817663272125448220) (lf 1543626759) (lf 1543626759)) (node (lf 34637770711055) (lf 139654889652278) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415255) (lf 1107994370387132486) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 891813892295540772) (lf 3244301) (lf 3244301))) (node (node (lf 11745222791) (lf 6420223629252828135454) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 16913400032) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353181) (lf 738665111048454152) (lf 16980353181) (lf 16980353181)) (node (lf 3457357) (lf 108864000032838) (lf 3457357) (lf 3457357))) (node (node (lf 253979) (lf 7822230227550390878248) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1130494775464869902) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 7969885229540465754124) (lf 16040960235) (lf 16040960235)) (lf 756694358199435294)) (node (node (lf 127004935774343) (lf 7822320302841473335342) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980237) (lf 137999849750566) (lf 13758980237) (lf 13758980237)) (node (lf 139104664461493) (lf 101165002719252) (lf 139104664461493) (lf 139104664461493)) (lf 131953476263988))) (node (node (node (lf 7305658333200028598407) (lf 7822194192156302082076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 139653010751560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401673) (lf 1071975468972752984) (lf 5973401673) (lf 5973401673)) (node (lf 3440927) (lf 8707836070477622345764) (lf 3440927) (lf 3440927))) (node (node (lf 1220629) (lf 1144009973467299870) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 85221278351368) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 74773770403848) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1062958370959196230) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 138553498861608) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609349) (lf 1130494775867523092) (lf 15369609349) (lf 15369609349)) (node (lf 132507057823917) (lf 738668409583337486) (lf 132507057823917) (lf 132507057823917)) (lf 123156242350110)) (node (node (lf 57727649128485) (lf 139653010538542) (lf 57727649128485) (lf 57727649128485)) (node (lf 184723389907016) (lf 1130537658029604902) (lf 184723389907016) (lf 184723389907016)) (node (lf 1144050111280365782) (lf 7305649325995941199894) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 123158724673603)))) (node (node (node (node (lf 1335429) (lf 963886879429279828) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1080980470881746996) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416787) (lf 135250333057072) (lf 16443416787) (lf 16443416787)) (node (lf 1139548161054703836) (lf 972859988790345750) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1155085) (lf 1144014371379658780) (lf 1155085) (lf 1155085)) (node (lf 11363464594523139899412) (lf 131955623100494) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 104576584825608356753915930) (lf 1108016360619688046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211569) (lf 1107976775717945382) (lf 3211569) (lf 3211569))) (node (node (lf 5838725143) (lf 963857187447881758) (lf 5838725143) (lf 5838725143)) (node (lf 1466523) (lf 698136016963354636) (lf 1466523) (lf 1466523)) (node (lf 7852564517) (lf 1062924286098735112) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 1071975465952804952) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1144024268058198060) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 891797948437413910) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203773485231) (lf 972855591817641998) (lf 140203773485231) (lf 140203773485231)) (lf 900814494413422636))) (node (node (node (lf 11074084997) (lf 139652338729027) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1080976072969388086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 108862053679174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 747687705076613156) (lf 3449251) (lf 3449251))) (node (node (lf 112710479093893) (lf 1080980469271134236) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 131956429455444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820749) (lf 666607518621007880) (lf 6241820749) (lf 6241820749)) (node (lf 3522875) (lf 129749620490288) (lf 3522875) (lf 3522875))) (node (node (lf 963870386419851398) (lf 138554572521502) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 137998105378828) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 828752500785184780) (lf 6912794663) (lf 6912794663)) (lf 954852741669879836)) (node (node (lf 8412526040113556504708) (lf 139653010522156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760746303624) (lf 891802896575283236) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662515) (lf 738671709728833556) (lf 16443662515) (lf 16443662515)) (lf 963865983540813870))) (node (node (node (lf 4764917767) (lf 1008893188418813980) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 131954817744968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 10402725968) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375385) (lf 891802891542118436) (lf 3375385) (lf 3375385))) (node (node (lf 1171597) (lf 1144006674932367390) (lf 1171597) (lf 1171597)) (node (lf 135802102669479) (lf 85221278965768) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 8781388844198808289288) (lf 6376054815) (lf 6376054815)) (node (lf 3178833) (lf 135252279214160) (lf 3178833) (lf 3178833))) (node (node (lf 1269907) (lf 1008906383363850280) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 85221681266702) (lf 17114325151) (lf 17114325151)) (node (lf 15772246187) (lf 1062926485121794060) (lf 15772246187) (lf 15772246187)) (lf 783713201077731358)) (node (node (lf 8486322024707362447522) (lf 1144024268192415790) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906480269) (lf 1130512369261789222) (lf 15906480269) (lf 15906480269)) (node (lf 1135041812513849524) (lf 891794097059708948) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954863182198366262))) (node (node (node (lf 9740205152082650513412) (lf 1135001674566696988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719401) (lf 138552155947084) (lf 3288719401) (lf 3288719401)) (node (lf 5973385289) (lf 1130538760896692312) (lf 5973385289) (lf 5973385289)) (node (lf 3178789) (lf 1107975676206317604) (lf 3178789) (lf 3178789))) (node (node (lf 46732801187861) (lf 1080962877219045406) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 891797947497889800) (lf 499755) (lf 499755)) (node (lf 1925349) (lf 1062950676256882696) (lf 1925349) (lf 1925349)) (node (lf 3178857) (lf 9003074066341757288518) (lf 3178857) (lf 3178857))) (node (node (lf 10551960965571011592206) (lf 139654889537576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125358554284164) (lf 101165002088468) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104127590605) (lf 9002749776382260445198) (lf 139104127590605) (lf 139104127590605)) (lf 138549405138974)) (node (node (lf 92919941079177) (lf 1008906384169156660) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 12349038640) (lf 14430150867) (lf 14430150867)) (node (lf 1144050110474928310) (lf 8781388851895389683734) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 139651399090243)))) (node (node (node (node (lf 1204363) (lf 131955623747668) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 131956429193268) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443449557) (lf 138003206307928) (lf 16443449557) (lf 16443449557)) (node (lf 9335178535360133824700) (lf 972859989864153110) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9887797112474035109892) (lf 1080973872201269276) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322573477) (lf 131955757334606) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413)) (node (lf 3424565) (lf 118759604551728) (lf 3424565) (lf 3424565))) (node (node (lf 47832447049751) (lf 139648580567070) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 738675560435449868) (lf 2056347) (lf 2056347)) (node (lf 2007269) (lf 9076861008551869251592) (lf 2007269) (lf 2007269)) (node (lf 756694358065217564) (lf 1099008059235991656) (lf 756694358065217564) (lf 756694358065217564))) (node (node (lf 99517413531813) (lf 131952938696748) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 137998776467478) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788374702) (lf 1107963581578412046) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 963864889196724268))) (node (node (node (lf 11074183301) (lf 16913268899) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1008922876978036790) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 108862053875782) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 891802890870849572) (lf 3383707) (lf 3383707))) (node (node (lf 25840603750411) (lf 1144031963565965340) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 139654084591700) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305037) (lf 7305586267904576503816) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 1071975465952673840) (lf 3440961) (lf 3440961))) (node (node (lf 5972877321) (lf 7895981175048344272936) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 1098963530625744908) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 738667311682322444) (lf 16577781959) (lf 16577781959)) (lf 123156242333724)) (node (node (lf 88859811084653856798556166) (lf 7379508373079091216430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772246155) (lf 972867689868099620) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 8781397857995132813332) (lf 2007157) (lf 2007157)) (lf 139649655005230))) (node (node (node (lf 11208302727) (lf 6641584557038233780252) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 1135023667752370248) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 130852286480464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375389) (lf 9002902910864219226148) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 7822194193255813709854) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 698134917183275016) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321375) (lf 7305658325498614562824) (lf 15101321375) (lf 15101321375)) (node (lf 3424597) (lf 972886377069412422) (lf 3424597) (lf 3424597))) (node (node (lf 10478164980977407000588) (lf 1135017068535021608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 137998239596558) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 9076861010750892507148) (lf 139104396091627) (lf 139104396091627)) (lf 900809546275553310)) (node (node (lf 1384489) (lf 138550142681134) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 1130522264866586662) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 1098959680724336660) (lf 7986667575) (lf 7986667575)) (lf 138550680248374))) (node (node (node (lf 13490004101) (lf 1008901984511967260) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 1080980472492359756) (lf 3691421747) (lf 3691421747)) (node (lf 119311441764553) (lf 138004682096744) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 91264834207782) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626117) (lf 819741998834958366) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007659) (lf 972862740790706184) (lf 1007659) (lf 1007659)) (node (lf 1990887) (lf 891787499989942280) (lf 1990887) (lf 1990887)) (node (lf 3342697) (lf 1062968266563715152) (lf 3342697) (lf 3342697))) (node (node (lf 12819095703) (lf 7379508371979579588652) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 85222084116500) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368016167116) (lf 747675610448707598) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 774711505823563816)) (node (node (lf 101166412513444) (lf 1080973873811882036) (lf 101166412513444) (lf 101166412513444)) (node (lf 14430134419) (lf 10402529328) (lf 14430134419) (lf 14430134419)) (node (lf 974953) (lf 891795194289455126) (lf 974953) (lf 974953)) (lf 963882476215304259)))) (node (node (node (node (lf 1089541) (lf 139652205142100) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 139654889635892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832803989) (lf 129754721378412) (lf 14832803989) (lf 14832803989)) (node (lf 1148555360443547838) (lf 1098960780235964438) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 13758472331) (lf 1008918477186629660) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 16913268814) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 7969624018563054534664) (lf 2056415) (lf 2056415)) (node (lf 3408183) (lf 108857020432432) (lf 3408183) (lf 3408183))) (node (node (lf 100615985488007) (lf 1144030864188538910) (lf 100615985488007) (lf 100615985488007)) (node (lf 499757) (lf 137998104920076) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 5534689831825006821388) (lf 7449944167) (lf 7449944167)) (lf 783712101566103580)) (node (node (lf 125905424130181) (lf 1080980470344876076) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333810761) (lf 1098963531296833558) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175186156) (lf 675621311187435540) (lf 16175186156) (lf 16175186156)) (lf 138550009159724))) (node (node (node (lf 1006706695) (lf 16913399971) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 131956429209654) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653084887) (lf 1071965573368102982) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 1062939679261065252) (lf 3293449) (lf 3293449))) (node (node (lf 9961593097067773902854) (lf 138554572505116) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11437512780695877238806) (lf 139653010866262) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980353237) (lf 9076473698983914684424) (lf 16980353237) (lf 16980353237)) (node (lf 3211591) (lf 1108015258624950320) (lf 3211591) (lf 3211591))) (node (node (lf 153937533648904) (lf 783718699374067752) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309039) (lf 698140415144149006) (lf 4228309039) (lf 4228309039)) (node (lf 7047028777) (lf 972854491231944716) (lf 7047028777) (lf 7047028777)) (lf 138549405122588)) (node (node (lf 96218610196615) (lf 7896026214343152943150) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162573) (lf 1071946881670430756) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576213) (lf 1098959680723877908) (lf 139104664576213) (lf 139104664576213)) (lf 954862087988478004))) (node (node (node (lf 13355835527) (lf 6641602571436743295004) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 1135024767264014408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 118757658525784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 1071946878650286116) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 7379481342685233922078) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 738675560167014408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321433) (lf 8707610875103090622472) (lf 15101321433) (lf 15101321433)) (node (lf 3424599) (lf 1098987168514834502) (lf 3424599) (lf 3424599))) (node (node (lf 12684861589) (lf 1080980470076440616) (lf 12684861589) (lf 12684861589)) (node (lf 13758963845) (lf 1098963530759962638) (lf 13758963845) (lf 13758963845)) (node (lf 139104127639725) (lf 6125057700878335901710) (lf 139104127639725) (lf 139104127639725)) (lf 86866653634590)) (node (node (lf 26940786663433) (lf 1080981569990737966) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 1130533259983028262) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204310323415) (lf 9076897043945958047764) (lf 140204310323415) (lf 140204310323415)) (lf 109962102161480))) (node (node (node (lf 80396297311661228071944203) (lf 810733700068573212) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282388627) (lf 1144031966787190860) (lf 12282388627) (lf 12282388627)) (node (lf 119311374647496) (lf 138005219033192) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326247) (lf 101166210678822) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 1144014371513876510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548459) (lf 1062934733338279944) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 972852292208951304) (lf 1990819) (lf 1990819)) (node (lf 3162479) (lf 129749620686928) (lf 3162479) (lf 3162479))) (node (node (lf 1843357) (lf 7379517379178834346028) (lf 1843357) (lf 1843357)) (node (lf 98531217821735768159698950) (lf 1130534358286712852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076637231) (lf 1062927584633159694) (lf 61030076637231) (lf 61030076637231)) (lf 963862690173468712)) (node (node (lf 3154485291) (lf 1008918478797242420) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 10402725936) (lf 64327403610133) (lf 64327403610133)) (node (lf 958553) (lf 891813891356016662) (lf 958553) (lf 958553)) (lf 138552155930691))))) (node (node (node (node (node (lf 1106053) (lf 15033024579) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 138550545334324) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879316) (lf 138004682096688) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2089211) (lf 891795194960723990) (lf 2089211) (lf 2089211))) (node (node (lf 13624270987) (lf 819740899323330588) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 139654084526156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 1108015258960576620) (lf 1007709) (lf 1007709)) (node (lf 3457327) (lf 972868785957175334) (lf 3457327) (lf 3457327))) (node (node (lf 2080563219) (lf 7896125284738862252062) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 1130537656016338952) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 972852293282758664) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 1108015258624950352) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 7896107278036934131756) (lf 1368227) (lf 1368227)) (node (lf 117661167575174) (lf 85222217875478) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735783) (lf 891790798524825614) (lf 140203907735783) (lf 140203907735783)) (lf 783720904101576748))) (node (node (node (lf 2483134469) (lf 138552827732054) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1144024268729286710) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 135252279517302) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 13758603405) (lf 138548934721564) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759972) (lf 1008923978502946900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 666607514862911496) (lf 2056395) (lf 2056395)) (node (lf 3440955) (lf 1107994367903711280) (lf 3440955) (lf 3440955))) (node (node (lf 963857191810515078) (lf 131956429013022) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 137998105182220) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 9002677717688710758412) (lf 7449927719) (lf 7449927719)) (lf 900805692213452828)) (node (node (lf 8412526040113757855906) (lf 1144031964639707180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512009) (lf 90170355744804) (lf 13490512009) (lf 13490512009)) (node (lf 7986913395) (lf 738671705970737172) (lf 7986913395) (lf 7986913395)) (lf 954858789453594670))) (node (node (node (lf 2617368583) (lf 6346391615862070296604) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 7822338331533634011208) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 101166076264484) (lf 3162383) (lf 3162383))) (node (node (lf 11745353871) (lf 7379454321087469649950) (lf 11745353871) (lf 11745353871)) (node (lf 105015777091735) (lf 17047617760) (lf 105015777091735) (lf 105015777091735)) (node (lf 9298167940976408625308) (lf 7969732104954111623176) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3539277) (lf 118759604551760) (lf 3539277) (lf 3539277))) (node (node (lf 221195) (lf 1008905283852206120) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 85221681004558) (lf 17114325175) (lf 17114325175)) (node (lf 15906726091) (lf 891789699013197836) (lf 15906726091) (lf 15906726091)) (lf 774708756708950046)) (node (node (lf 100617059360903) (lf 7896107279136445759534) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 101166211096614) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 1062950677062189076) (lf 139104664330421) (lf 139104664330421)) (lf 138550546030644))) (node (node (node (lf 1122313) (lf 7895981168451274506268) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 138554572865608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 1130534362850115672) (lf 5973401673) (lf 5973401673)) (node (lf 3473695) (lf 1062939679261524004) (lf 3473695) (lf 3473695))) (node (node (lf 3557007381) (lf 810734799580200990) (lf 3557007381) (lf 3557007381)) (node (lf 12416630952) (lf 137997836484616) (lf 12416630952) (lf 12416630952)) (node (lf 843843) (lf 891813890416492552) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 1071965570348154950) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 139653010489384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125358554317000) (lf 85222083657748) (lf 125358554317000) (lf 125358554317000)) (node (lf 139104396091597) (lf 7969732108252646506510) (lf 139104396091597) (lf 139104396091597)) (lf 123155906060318)) (node (node (lf 57727112224777) (lf 138554572652590) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1107976778201088038) (lf 1728595) (lf 1728595)) (node (lf 1144050111280365750) (lf 738672807629848598) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 131954818441288)))) (node (node (node (node (lf 1138823) (lf 963886874261880899) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1008923976355463220) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 138005219033136) (lf 14295916693) (lf 14295916693)) (node (lf 1139548161054703804) (lf 82470352060438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 24740957888523) (lf 7822320292945868685340) (lf 24740957888523) (lf 24740957888523)) (node (lf 11363716799950764785684) (lf 138552692867150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (node (lf 3244337) (lf 9076861025044543668262) (lf 3244337) (lf 3244337))) (node (node (lf 5838659591) (lf 123155906150430) (lf 5838659591) (lf 5838659591)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 1098953083654569992) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 1098997064119681112) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 1008918478260371500) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8781623034677966864398) (lf 140203773452463) (lf 140203773452463)) (lf 918828892922937388))) (node (node (node (lf 1122437) (lf 16107962403) (lf 1122437) (lf 1122437)) (node (lf 1062952877763674252) (lf 954863182198456374) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103366625961301253300994070) (lf 138001997496390) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023))) (node (node (lf 112711552966797) (lf 1144030864054321180) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 138553499222100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 130849266335792) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 139654084149278) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 1062934733606715404) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 7305649320498383061004) (lf 16577847527) (lf 16577847527)) (lf 954848888547205148)) (node (node (lf 1368103) (lf 138554572636204) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1130512369127571492) (lf 5302231115) (lf 5302231115)) (node (lf 16577880275) (lf 8707601874500905631764) (lf 16577880275) (lf 16577880275)) (lf 123156980588590))) (node (node (node (lf 4765048839) (lf 1080950782456741916) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 138551887511624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 16845176912) (lf 135804653068439) (lf 135804653068439)) (node (lf 3408153) (lf 7969885242734605287460) (lf 3408153) (lf 3408153))) (node (node (lf 1171593) (lf 6420241643651337650206) (lf 1171593) (lf 1171593)) (node (lf 135802102669463) (lf 10402881584) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 9076536749378697986056) (lf 6375989279) (lf 6375989279)) (node (lf 3211601) (lf 118759604682840) (lf 3211601) (lf 3211601))) (node (node (lf 1269899) (lf 900812289685913640) (lf 1269899) (lf 1269899)) (node (lf 499761) (lf 137998239399950) (lf 499761) (lf 499761)) (node (lf 9224444023324234301610) (lf 972854492306014220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810737553727979550)) (node (node (lf 8486285992611741450374) (lf 918829986730311726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472097464460) (lf 91269867634726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1103514964915290292) (lf 81370840432660) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 963870381587324982))) (node (node (node (lf 11342520455) (lf 1144008873821437980) (lf 11342520455) (lf 11342520455)) (node (lf 3288703017) (lf 139651667574860) (lf 3288703017) (lf 3288703017)) (node (lf 729173) (lf 129752774836328) (lf 729173) (lf 729173)) (node (lf 3195173) (lf 9076861023945032040484) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626131) (lf 1144013272002232350) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 1130512367248523272) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 1071957875511640072) (lf 1990885) (lf 1990885)) (node (lf 3211625) (lf 9076861042636729712710) (lf 3211625) (lf 3211625))) (node (node (lf 10551960982613777399830) (lf 7527055302971760164908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125358554316932) (lf 101165002874900) (lf 125358554316932) (lf 125358554316932)) (node (lf 139104127590573) (lf 9076536752677232869390) (lf 139104127590573) (lf 139104127590573)) (lf 138549068849182)) (node (node (lf 101716168335497) (lf 1080963978207084596) (lf 101716168335497) (lf 101716168335497)) (node (lf 16309199059) (lf 16845832240) (lf 16309199059) (lf 16309199059)) (node (lf 974965) (lf 7305658333195195957270) (lf 974965) (lf 974965)) (lf 954875282128011340)))) (node (node (node (node (lf 1335435) (lf 131955623100483) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 138553498959924) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564368533) (lf 12349300840) (lf 14564368533) (lf 14564368533)) (node (lf 140204310388927) (lf 9002983967960930648086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9887797121270128132100) (lf 1135017067729715228) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 138552827101262) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 5534653800828964536328) (lf 1810587) (lf 1810587)) (node (lf 3506485) (lf 12348882992) (lf 3506485) (lf 3506485))) (node (node (lf 100615985488019) (lf 1008922875367424030) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 747682759690207244) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 639588116121894924) (lf 16443547813) (lf 16443547813)) (node (lf 774708756574732316) (lf 1108015258624950376) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 95119098552453) (lf 138550008463404) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 1062934734277804054) (lf 57730333745223) (lf 57730333745223)) (node (lf 1144046262788341934) (lf 9003074035555431710734) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 963864884029186092))) (node (node (node (lf 1220741) (lf 16913268803) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 1080980471015964726) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415315) (lf 138001997692998) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178761) (lf 90165322580004) (lf 3178761) (lf 3178761))) (node (node (lf 43432789794827) (lf 131956428996636) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 139654889898068) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 675614716265152520) (lf 16980386013) (lf 16980386013)) (node (lf 3522881) (lf 1108004263508508720) (lf 3522881) (lf 3522881))) (node (node (lf 5972860937) (lf 1080958479843557416) (lf 5972860937) (lf 5972860937)) (node (lf 516151) (lf 1130537656284774412) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 101164465389580) (lf 16577781927) (lf 16577781927)) (lf 123155771842588)) (node (node (lf 88859811120682653817520134) (lf 1008905284254859310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128656552321162) (lf 90170356203556) (lf 128656552321162) (lf 128656552321162)) (node (lf 7852679221) (lf 101165002260500) (lf 7852679221) (lf 7852679221)) (lf 900818886352986164))) (node (node (node (lf 13355786375) (lf 7822176177757792567324) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 1144030867007111240) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 138004682096720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3391773) (lf 9076689887159191650340) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 1008900885134540830) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 698136016694919176) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 747672310303211528) (lf 17114587351) (lf 17114587351)) (node (lf 3539285) (lf 108858631127110) (lf 3539285) (lf 3539285))) (node (node (lf 10478164998020038606868) (lf 1144024267789762600) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 1062934733740933134) (lf 680003) (lf 680003)) (node (lf 132507057873101) (lf 6051198666989325418510) (lf 132507057873101) (lf 132507057873101)) (lf 900806791725080606)) (node (node (lf 26940786663461) (lf 1008922876441165870) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806735) (lf 91269867831334) (lf 61028331806735) (lf 61028331806735)) (node (lf 140204310421719) (lf 1107966880113295380) (lf 140204310421719) (lf 140204310421719)) (lf 138550679461942))) (node (node (node (lf 13490266249) (lf 1080959578549895196) (lf 13490266249) (lf 13490266249)) (node (lf 12282405043) (lf 1144030867275546700) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509769) (lf 134150821412968) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211559) (lf 972868784883105830) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 1008906382692761630) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 1130522262853320712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 8707754990291166740488) (lf 1892515) (lf 1892515)) (node (lf 3539307) (lf 1071975465952673872) (lf 3539307) (lf 3539307))) (node (node (lf 8191210140077751713934) (lf 7822230229749414133804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 137998642249748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855504637150434525356) (lf 101164599607310) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783718705078321192)) (node (node (lf 92919873962120) (lf 1135017069340327988) (lf 92919873962120) (lf 92919873962120)) (node (lf 16309182611) (lf 16844980272) (lf 16309182611) (lf 16309182611)) (node (lf 974937) (lf 82468741185558) (lf 974937) (lf 974937)) (lf 123158993854540)))) (node (node (node (node (lf 872488965) (lf 139652204494915) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 900819986267308086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443416725) (lf 138004548485228) (lf 16443416725) (lf 16443416725)) (node (lf 1148555359906676926) (lf 1107967979624923158) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10537246853) (lf 1080976071224557596) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025317) (lf 17047486542) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 630578721601978376) (lf 1826971) (lf 1826971)) (node (lf 3424567) (lf 972886377069330480) (lf 3424567) (lf 3424567))) (node (node (lf 118208171532423) (lf 1008923974879068190) (lf 118208171532423) (lf 118208171532423)) (node (lf 499741) (lf 101165472776204) (lf 499741) (lf 499741)) (node (lf 7986815079) (lf 6124985642184786214924) (lf 7986815079) (lf 7986815079)) (lf 810737553593761820)) (node (node (lf 99517413499013) (lf 1144030865128063020) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 1107970730551590934) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175186156) (lf 828744804740546580) (lf 16175186156) (lf 16175186156)) (lf 139649520787500))) (node (node (node (lf 1543577607) (lf 17047617699) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 138553498976310) (lf 61026184060967) (lf 61026184060967)) (node (lf 122610110881943) (lf 1130534361642156102) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 1071946878650023972) (lf 3326217) (lf 3326217))) (node (node (lf 9961593105863866925062) (lf 139654084132892) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11437512784544503480342) (lf 138554572980310) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832803997) (lf 738665108900970504) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 1108016358136594480) (lf 3227975) (lf 3227975))) (node (node (lf 153937533632520) (lf 7895990182247599030312) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228309023) (lf 738675560569667598) (lf 4228309023) (lf 4228309023)) (node (lf 13282128667113555558440) (lf 76972793659404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 138548934631452)) (node (node (lf 127005338443943) (lf 1008906383766503470) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249052440094493458444) (lf 1098968479434702884) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104664576181) (lf 891813891221798932) (lf 139104664576181) (lf 139104664576181)) (lf 963869287243235380))) (node (node (node (lf 11208417415) (lf 6715389547731715719196) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1144031966518755400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 138003205652568) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 1098968476817162276) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 7822203200455068467230) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1130493675550572552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305049) (lf 101164196954120) (lf 15101305049) (lf 15101305049)) (node (lf 3490135) (lf 1107994367903793222) (lf 3490135) (lf 3490135))) (node (node (lf 12684861581) (lf 1135023665604886568) (lf 12684861581) (lf 12684861581)) (node (lf 15369674953) (lf 1107970730014720014) (lf 15369674953) (lf 15369674953)) (node (lf 130307900154029) (lf 738668407435853838) (lf 130307900154029) (lf 130307900154029)) (lf 954849988058832926)) (node (node (lf 57727649128487) (lf 1135024765519183918) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513254010252525640) (lf 1071947981182058534) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140204310323383) (lf 6125057705276382412822) (lf 140204310323383) (lf 140204310323383)) (lf 109956397858883))) (node (node (node (lf 9597722763) (lf 1008905283046899740) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 131956429389900) (lf 16308953267) (lf 16308953267)) (node (lf 123159866687688) (lf 1130534364192292972) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375405) (lf 7969885243834116915238) (lf 3375405) (lf 3375405))) (node (node (lf 954862087519248530) (lf 1080973872335487006) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548443) (lf 1130533257969762312) (lf 1548443) (lf 1548443)) (node (lf 1089999768121016482) (lf 74773770665992) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3244399) (lf 130849266532432) (lf 3244399) (lf 3244399))) (node (node (lf 15033680028) (lf 819749695416352812) (lf 15033680028) (lf 15033680028)) (node (lf 127008023060679) (lf 1130538756333289492) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808201775) (lf 1071934784022118414) (lf 61029808201775) (lf 61029808201775)) (lf 123156577935400)) (node (node (lf 11745468587) (lf 1144026467618357300) (lf 11745468587) (lf 11745468587)) (node (lf 12544308438262711230546) (lf 16845176880) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852597337) (lf 101165136740374) (lf 7852597337) (lf 7852597337)) (lf 139651667558467))))))
set_option maxRecDepth 524288 in
private def p24890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41c60bd81288c3f187c730443d9cb607dc21e906b0882401a837c6f320db1b9431e806ca0d7018c7a3443d998a04c46d5803f020a396c0fd81f703d239341a985210736419c20b80372016108c23b837b0d761c2431b843d00da3fdc0ad80fd01ba05fc26c845c887b061c72d81e9176214dc21e806d1fee40540ad817f019a3f640bb500b9cb6401c8058e5aa0cf396c726839b0a420d4c0f4906708460dec36086e50de641ac00e841706da140429f506b9cb6393429083530736108c1bd86bb0e1218dc0f4806ca0d3396c2908353073607a483384231f5a0dea833ce5b08fa106480750658bea396a805c537059a402a7eac63f1faa14fa225cfd50c7d111e2258446a0c70184228838aa0c312ec210505f80ae0e2282ec38f0711416e03183888df31c2c37c50598e12191a37fc7030dfd415e33a8270a0ab032411a8270a0a7060c80d81b5056208d409280150191414620a847c8d471c3c35182f6a09f140420b8fa4a09b0c9c15650198306077480c504b80da14b41a9863f0c7a1abc37286c30cf60dec088901aa09316a42f2504787b240f4822c52507b20de2821c1870db141060178078a07f105c23e503d817e192c35f468b89da164a33ac68b0ce940ee17e825ca05f00cc8175039888a0b3c0945037854210642e75035859e0b9a240c4230bd1104e26f8413090140ce27b801aa0630d4c15b8ff52036402680486c0a05f0f341b543cb87960f142554447888e12aa816c0430a510b562d6831685a30b4416a83168dd31c2c37484e8a057061c0e85029883e0a842e75027859a0742812c5450b25408e2fb8e60a043195c331501f840e0c5a80ec1830a560adc0db501b830614b40db5019847a06d2294c3530a5210941bd5017800e145420a836ca02b056c809c0070022404620b80fca01f17ec72f461f97660b3c222847f025217a426e81750c3e4036297900b8bf63d8472f50098dca19ea803c5f51cc110fe21f8439095540167cd86eca00708fc0da4fa382e604a222dc3a71f45116622c849908b53d560318f54a0030fb422b4fff8b52145427f4ffd8a2a10547d24ffb856e3f8a7fcc5ff1c8e0a8472f4ff78046007c6984ff58a5210ac1bd4ff38dca18f27f8c05300f13fbe29a805707153f8e0c18fe29fdb08d42ca4feb830608f40da80bb1fd319e4325c7030c953f9e005800702493f9600381269fc7148c02581b6855f01741c442ab855e0bec15546d980c61b627f0c441070904b624a848f068e1872094c12d002204a22e8c0d901f517362e884ef0b993f7e18082f90c3d1a0e38086829fbb07f41264fdb8a3206b2207c2d7059e07d2164c40f09550b0e16482c3062d3f661a2834903a53f5e06c81269fab1abc37a41918302009c10c81909fa703640804fd18a8a15e27e7c0d900fe006a2f6c5a90b9d17a62f484f50bd93f360c38fcb8a6e074a7e4c4b3096a0dba356c2f70d721ab234fc7070d3d3f1e1f785b29f8b0624100801a9f5f010c7d74fc38a5a0de61a983789f830d4c027837a9f7f09dc18b4fbd806e03f27ddc1870a6613fa7dcc5970c6d3ede070843907f13e7e1ca8f9e9f6b07bc2998055039d3ece036866f8cde1c2c31c468f8e061a3a7d5c53f036a165c376468b8e121a2a7cfcf9f1f5601b27d8cf9b0d993ebe1a983791f5b01b435d8fab8e1218da7d4c5f118b53e9e1d0839315dd1b5638386d49f4b0eac7d1c02f06d93e8627f86090b5e12aa7cfc353030619d435d81b70baa0dea382c2f70d621c3c351462d8c5a1c127cec66d1f371c2435d4f99830206427cbc6450ce13e562e386109f27036407e4f9189b60d3430f4f8f8c0e135c2f0861c9f1b051419f810b02dd3e2e0a28341017205c27c4c5c30b7a13fa7c3c5451f053e1621886dd0cc9184e26086129f07181430886130b52143c27f40ff81fe002c0814f81830a00b428b829f03e206aa312c03706d1188e00286250c453dfe2a483b68ca31c1c3284f7d869618827bdc50703213de61a3861a8837103420d84aa9eef09fc18b4f7589760f3a16dc27705b53dce20f81009d9b3b1c76485f91d993dc6221838c9edf036409546218c0e18827b6c1850072006a7b5c51107920dba7b4c1ff04511bf638486fc96b32d6c5ac84aa9ecf3d8c3774f658a3200e41b54f638e1619ba7b0c5a90bd53d7e01a82a30201022e0a7808a9d7f147428f8ebe9ebb133c4c94f5b8c0e187a7acc5450b213d5e30381d30a6614dc3104f558a720e227a9c53703a13d460c381d29e9f037c0924f4d81b204927a5c0f701e2006a7a4c1ff04c53d1e29c838c8df7061c29c81d28c8b1c0c32246c98e1e1b2234cc7030df518ce31986989e8b12dc7a1c32b1e83181430946d98a720742365c70f0db118be31786ca8d031c3434046df8dce1b7a36ec62d0db93cfe34a87070cb1186e303861a9e7b07fc12f4f3b89ea13e42c845e78a5e179a79cc18903160c5a79bc1ff045d3cd61d984aa9e67181419785730c293cc619b8f249e5f1acc32bc70d0cad3cb60ca832704511a4e38686929e5711841f484029e530c7c44b4f2783fe0c9c18b46358c6a1b642184f2584ea0aea791c51506d9165e38486748b2b165427985968d6f18cc35b46878e021a1a342c70f0d093c8606c801a9e3f0fb42104f1d8d62198638786608cd31b9c334465d864e08aa318c6310cb9) (q (ReplayFast.packedGroup 6 0x35a41c98d629f8f38d41c98e3a9f8714847d5c3791f3f3ec41f14f959cb640247a94f7b87aa192611e807b0a5a1c1a0d9cd631a5e01ec7138e35047a011c32480bf01b2192c0958679056206ca7abc52d047a1c0e3818e5a9b5b0ee41de8e531b5314441b54da5804a188a324ce351ac6389c6d48d2f030608f4023802500f602fc324864b0cf206cc0da82b109ce04ac06a86228133026400d4bb38c3e369c6ab8da50e1f3e44296823d0e051c3679d85e48e170f541e98d6a8e0f02fc7f481b48dd71bac72783931cc51c0e361900b03691c0629981ce8dff36b41c98da88def1bfc2c046eb873a0e4472846e78a720e2a295c52b1f3d08ce02f82328dcb011c7f546e38a462eca368c1871ead18fe01e863e8d8b010480c46c1809e40c235cc3531fe906060c08f7a8d5f18147ca41578286055a0b5c14502d505c60a28170832706040c94159828605620a9c14302a505560a1815482df05140b7416d828a05b20dcc183037106ce0c181b286f70d4c1bd41b5830606d21bbc35306ed0df61a9837c8cd71ae4335465f8d72197a329c6e70ca518ae357862a8c531b9431446ab8dca1b0203ec70100f91aa638086c48d2b1c1c34a46278e1a189a34dc70f0d351a9e38186d08c871c2c32145438dee150a274c6eb09d11236371848c85ef1aac17b46a58d4e0bda320c6a905ed189e35282f680fb190403e40058c4e0012314c629000918ae31580049f2314b40278f8f87aa0de27c5c53107093d8602490449ea7013c80d4f33873240b2797c1871fb139860c28fda9cbf18247e341918a16064272dc04f1f8539662698fde8c2718143094e4d899e3e2a071c14d01c516ce30485b28413062410446198c0e186230ec6070c39073e0c381ce839b061c0e641678292059a0d6c185035906ae0c281aa834f06140d341a9830a06a20e5c1870395153e305854e8c231814308460f8c0a183a306c6050c190a0e0c58282834b06140d24177829605da30ac6050c29391e02f8f529c6f14d48314de7868e3e3a6d5c6071f211bee03186fa9acb1304799461f8092013c6ae40bb8176393430f80491ac908ce0c38129018e072a05dc0bb0466396a6b2cf2f1ac908ce1198dab1cb11c260f78646846708cc72d85f90bfe391c7308e5f08a214d41678f6084671c24723422d845a0bf4119470981761c2402a8e371cb2379c7d5861e9bcf02ec71b8e590e1201546f3804d1c9a3eae29c83a9071138de38480bb201a408a714c3a707111c266f38e291c6e1c2472c4e378176012c30f8e5b1b5718f48034bb383be3eaa37ac0570cfb14c41c4463d875211047f7461f8176396c726863d0cfa0e3c1cb8e591ffa397c2f8861f1c8d19f672d900f1c6e396c80390271c8e18f472d8e4d0a4202ec8068445059e38a40ef8fab176518f672d80bb1bce18f46d581330cf918f671b80bb1c9a396c31e83970cfb3fc472c463d9bce393472d863d1c52077c8188e610cfa14042828ff71cbe396420f85a91ff2173a33ece4d1cb6077c29083530dea1abc33e901b02223f827dac511205d07460f78055030e3ed4299825304b20742813c0bb1cb614147fe8e5ea01f180472c500d80aa07bc0e9500b8d5e19f2802c3b3079d07460e8900385820c5a7fbd04f01753fc67fe900e8deb396c29086f50a7d3eae0c1823f1f553f867b8837a9f9700bc1d58ff08c7b02ec72381ef00aa074c31e4f53830e0b5c7a94f71a00a14fa797c0cf0175397616682e682bb061c16685370399040e14c815d0205074e0c381d29a6314d47f04bb397663972369c70d0da533167978350887b0d4c21e441d8a6e0b347b042c9883a0b2205dc0bb1c6d06de0c181b69767403472d4bb180be061c16b8fca817702ec384c6011cb5191e0c386468db312cc270443d884e0dea0bac183200502ee0ba8e590db2396405d838f1cb611f420a900e8177331472c80bb087a36ac72381311bce40d431e443d82ea396421e86d9888218f221ece591c8e05d4662843d1bce018406c812b059e18f68328e60887b396c01f906b1c5210f427a84eb0a6a40dc73085f11cbd10f672d81e90db201b472d85230c7a1b9433d843f08791b667fb90150d770e941c4464785961b6231fc523203110fe02e838c82eb05d472c443da03235920bace471cb602ec0ba8de7206a401a0bace4702ea38a47268cc50086396c1cd81e9206239840988dab201e104e2d48515205105d605d8e4702ea379c16582e682eb396c726852106a633141cd804302ea108c1bd86bb0e1218dc7238187017607a40988dab20ce11d401b806d1fee40540ad81030542397c2f88e6103a714dc8134175a016391a0b2c547095502ee0fb843d1bce017c05d815f8a723dc205dce5b03f610f46f381f700be061c66281e917662ec472683530a420e6c02184130176108c23a837b0d761c2431b90771b56036401b8f93003601b47fb8165010610fa05dc4130086396c1cd82cb00be061c5d98bb1025604a400a800b01b2037c0b48dab20ee18fc31b817502e61abc3848d650d86191c8228e5d0a66074c11a825301760c5c03d8d3105ca057c79380b102f60d6423d44138086396c1cd852106a60b2c02f818720e6108c1bd86bb0e1218dc83b8dab01b2010c5d98bb1082610fc834801d1fee020c00d50778086396c1cd81e920eb0084036507388fe) (ReplayFast.packedGroup 6 0x359e28b81aa9ac7123c22b4d6189d60e226acc02d00f1355e1938f36926b015403c490d9e2e1c2678985ff1e35116678b84591cde3c4c2ff8f1b1f023b4a37fcf630dde14fa22cc0cf1e0e3af422c8e21121a366402986ff008e01247478eef0a7238a237fc053126a1c241ea83d70dfe3bba384cf171e263af41ce8fc307c63bbc36685971fbe3a3c3848ed2968303441e7445981a2116249ac38f074e3bbc52c8f1688b33c4c22c89350266376a49ac02f1e263fd478d85ff1e2d116675e8d550422063411681051e260e9c03b8eef08b23c5c21381e5126924360f28f168e1714640d547038a3206a237fc67d1e31192e29181e1036910f6296804f047e0f4c38142d78ad616720dcc521072606e41bc429984b607462998f508367096c38040c1809a10f2002c2d7018200141c780bb0dfe358c0d98d59009a01dc3258d67121a40346b786b90d7e1a9c0e8870b07c507465a08b3f03a204cc6ab829905d134d60b4817e921b0b5c6b0464b875600120d9c2d7018206cc00283ab1ace391c6b785f91ad114a632f815885af00141d5890d009202ec1ea80c100aa00141c78d6b1cc638ec03b80d11a6a01ec6b68e690a66073c8158235017e192c35f83770a52109c73682d71bd535b60248f61048240f26b5c90d01760f540248005071e3f0a6aec537039d34a613f8e5e9463081c27f458184821602386c41f06dd1bfe06080551e8d02062a580810411030606080050dfe0eac6b346ff818218046b440d58a5e1c32060c005121a02ec060838f1cae38b2060c005071e243405d8f910d7e192c02483d5018208f408380bf03be01ec0688d348183001406083ab1c710306002838f121a02ec71d837101823794719845f0bf217fc7218e4108261bfa060cf910d7a060c02483d506a6014c06880c11a5605a403d8fd7024e369c06a8da4921b00141d38e510c0224324a8c6011c7524361d583a71c9d1d5626a84e08e1f12d427046f7868e0c5a372c90d021628c2361c4b70c191926288836e8c3f14c41c641b380ee0012083c0470e1d00962a28ffe800b009402a8005208207bc6b04005804a01540029040808b3ec41f04005817606cc0028025020e011402a86e703de39141ea8fc31c9109a607980e2820f015482081ef1bc5009600281b3004a35646ae8d691abe077c7f88d63020e2544375842702f611fc6b34107804a35740d98d59000a35a46af81df01763fc46b186c11ade041c385852f0a46012c03982691ace11fc23e817b0c3e042c08681b720120dea30fcd6911fe1d542d185fb0a8a35b47c4890084d304cc6ab8ff50bfe35b2083c1df0a463564039806f020e358c72d81b98d7e3e6c35386ed1f29041e0ef852300963fbc1c58d6f1ad63fec11f86e30cf2139437b40bd882e0db2012c005036602ec7f886491bca034401283d51ca2389c71a8d2f0c3e148c03d8951021a1b92012cde5008a253c30f80251c5a34a4711852100f60de435f864b0d4e02f405f83e1021a09a41dc83bd14b6261c0178e2f0aca0daa012c353008a060c80d8f9101821af4361810b020e402c0dc823d016a38ec6958623003a00946d38ff51c8217fc81f8e388c933fc400281b30176075472a83d51ca2389c3248e351a5e3f7c33c86a7005e36b41f24e559bca01140ea807301a2395473583770d7e3e6c35386ed1eae38b42908f9587c214fc1dc900e9eaf3e5408580c09cd701147358fc31c5939ae7ca8115018139567288e271c6a34bc291807b0e0d37966f283d51ead1bfe71c81331b4d1bae4a8810d118d0df611e81b4800b001437580bb1fb235a47f78ffd1ade17c46b64005800a015437380bb005e01e40f78fda82270be416f40059fe21bac0d980bb1f56011473581832036395406890191f8e187c03d823d06a60f5405f864b0d7e19e41be81b902260014012903f0dfd395680d80bb0dd63ff472a81b31f56011406890191f8e01ec38383d50bf6394280dc5230a5a3942735ce27072638b272ace6b0726395280ccd35072634ba383c23d0e0d1bae05d8ff10dd5403e280836a9eaf3d5c6ef46498c3e19227abc0471bca37ac6f081df1ead401e24c84e09ff309f40714ff79c9238940ef8e3281af035c012807b0c453fd620f8f229fe3015c1c34feb89b605da7f4c4d309c12ebe5d68baf09553eae6f583931bc93e7e18582de8c5318a433d41b3805e06ca060c0491f221afc32580bd018201ec11e8d2a8c3f394471381df1c6906ce029807900a60e1c05d861f01a206cc0f78d611c92391472bc04914b314841ea8faa836707540fa81b31cae0f546b48a591ace11fc0bd90390bea35ba52ccd6903ea29640bd8129059e17e46b74a5988d2296272bce511ac6389c71a8d2f1fbe36b433c86a707c92ece04183c51efd19267288d631c4e38d42918fdf0b2e1bb429f85031f6a394a30fc1d500a60e1c05d86eb1fb23f6c7e381ef01a219241ea8e511c4e34bc291807b0dca41440b48e55207217c472b41b383aa06cc7cf8e230c3e3e545d982b11edd187e30f83531abe388c69581831cb63e5403d80250d860ac431580d5025519267ec8fc703660e4c30f8e2d0c9234d27cfcfe91ac635747cf8e5a9fd30f8c36685971f363fa47288e5b1c593fa67ef8e270c3e3f8629083789fbf011c11e852303690e2e298838a9fb739241c98e449fb3))) (q (ReplayFast.packedGroup 6 0x1bf41be8d1502e6011406d8e8f008235a40d98e6f004601b431c8f63121a35548048f1699070d3426d861c921b0334022467f819a3552321c4d30c39116602e867c836705cc1be8d15036611641c7867d1bc63bba22cc1b302e61164777867d074a190c6ed81031219190e0d984591dde05cc298838d06fa345409b8f1305bb110c16e44599da605cc02280db1d1e14b40d9837d1a2a01046b481cf1c5a0a747108ddb1cae414c1be8d15004205cc02280db1d1e01046b48245a0da19ea0e7c519007206aa0d9c37d1a2a011402c8e211e2e04c46ed81030bf63c6a06dc05b0365025627c85ce808b036c747837d1a2a366401e8c83190e02546428f17008a39bc01181cf0a0e008c291803d0c7218dc7b185970302064c31f864b036e09d41908243048a1a8c33f821e808b036c7478459006e32143218f13082e366428c8fef017a0db41dc8eef071e3c1c7c883d50089321606d8e8f06fa369468a46439e2e0df468a83a30c8602546aa8459006e0df468a8d99007a01b409a80231c423b4c7ca8e6e8c87036c747837d1a2a366431b85971e2e18fc75e409588b200dc78b8c891fea3c6c04a85ff1e25025678b8459006e32247fa8f1b0a0a036c747852306fa34540f08d9900f6105c1b683690a320ee473780950cee321204ac37d1a2a007c3218f63012a064c0a8828501fd32261c780db1d1e0df468a8d991e2e148c0f08fdb0c6e165c642c6c51d791aee01881a888b3376c78b84591d79160628c8fd488b3036c747837d1a2a07840108d99007a3f7c33d8ff3039f160403640db9e2e1aec0b98533039e0df468a80db08b10b760988e2084a7017c165902a81b71aec0b9853301b6073e02f902b05963b4a06dc1cf0d760df468a8d991d7a00f471080db04a60b7400e80230e1639ba16ec37d1a2a366401e8ebd0b461aec0e78e2101b6094c0f4806d0c723d8c16e8e6f006e40240c08d5504160df468a81e902b603fc07d801501620d644a942dd839e0df468a8d99007a3af435d8e2101b6094c01a870a84a73c6c282837d1a2a07a414282530c723d8c642819305b932161be8d1500460b76737829d1da5094e1be8d1500da008c7168e6e839f05cc299837d1e32345206dc0db05423b4a06dc03701b63dca081c0350a2e0a8c0d540db9c421aec1be8d1502e614cc6448c850016004406d81cf2056096412982dd062e040c20c81351e251aee0b985331f1e3bbc03186010d75402e0198368817b0e9405e4f8f86fa34541cd85211b3200f480586371f363e3a805c1d506fa345403680231e8e39ba804c5071ad93fbe28c803906dd3dfe0418f7e9fb31a3c1384fc78a420e6c01185071cd53eae2a582089f1f3e3c7834f19871e0e6c82d8eee837313e427685ce82e73c647d58e210dfa06e46aa8d6906fa34543798ff31fb6366402c8fc70082010c0b98e8e9f8f0df468a8d690372355437e8fc68dff141c28e86ff1ad93c6678c8d690dfa3c5c7ec8e6f0a0e147429f4fdb803e00f40364fd99fb218dc2cb8f191ad20df468a8fdb1d1e01040ba8ebc9fb73f647f986f30dfa3c6478b851d1ad214fc280850500723c6c769829f03d606aa323c1eb0c8d3f667d58e2106fa34547ec803b008200f40218e8f1b3205ce777815f1e2605cc1be8d15026e376c76982cb1e993f6637e837d1a2a06e46aa801f1ad201b27d5c6fd06fa34540dc8d55003e35a401f806d1da63eac7378f170372355401c837d1a2a3c646b486fd007e3f0c2828f1b0a0218dc2cb829f035607ac75e81751d1d3f5601c836c9f8f007c8374fc3803e14747354fab9e2e141c1be8d15007e1bf40dc8d55003e3c6428e8d691cd73f5403646fd9e2e0df42c08d14887710ec21a84aa83733c5c1be8d15037216061d08f0689cb0df40368d14837306e46b4837d1a2a03346cc803d00da03346cc8f191e2e14746b486371fe61bf43798ebd0a7e139473585809caf0df468a81311cad3d1e0f58ed28d771aec78941b99e323c1c0dc83d7019a36620dccf17003a0df468a80231cde00846ed8f471e3614140dc8eef1e3214746b4853f0de21a9c1f083b91eca0e9478981351c423b4c7cac15b01b23dee14e80fa9e8f146420f82a306de02a40d641b99e323c5c28e8d6906fa34541b880431e8e0de47d786bf003a008c01086a71cde376c28c8f071ade0f840dc850507720eb478d841906dd3dc620b86248e13107c3844d6f8a3a0f4c6b74f57806e3fd27a3c3d31e0d05d629381749cdb0a740d54e6b87ae3c1a722c525003e3912734c3b10a9d395e0b98e209cab01b4727cfb9036939161e98fae88b311647104e2d86fa34540988ed3053a376a6f2c539039d378e1ca8f069b4b077475e4d699d7a0df468a81e91e2d11660988dda86fb034422c807708b2075476981ef1d1e3af46d28e2100963c5c29181f11cde35540138211030219b42cb837d1b3201440da823f1e323d8c3778d690cfa3bbc7838dad872614fa22ccf071aaa11646d68de3005e0eac03c4de39d7a00ec02b805500a23bbc7478f7b1b3136b675e8459005e0eac03c80551d1e077c78b4da59aaa11647e58ed308b23af40ea81f103de39bc78b8e8f0a0e08442918d6d0ce23d8c34786ef1e0e14fc138838f072608fc7778f1908863e2a6b7cf7106f135b601382111f3135ae2218ff09ad311642828ffd1e35) (q (ReplayFast.packedGroup 6 0x7942908dad1ece064283fc14d029e3db483f80670f1e00748338b150a16078c84090671f322c5283fc21500ce1e3c83f83bd189a00e40f480bb20124206338868f04e208d483180d2a0ff12a424b83cf05fe0c44117821513213f661c783a108b230d24c8c5a313212eae0a7814b04b603225acc06701a502d63c78311060e02d412f8bab16b2078c01c869896b32eac3c78fd916b239aa7ecc311060e02d40678262975702d411a878f17563f6483ec02f15a93f6610a82710d1a3d8c0c88e6b807200bc56e4bab86220c1c05a825f046a1e3c00e907720ce1a642858f9917033f64338496f85963f9a34cc03716c605340a5813117562e041658124816b1e3c17f8311045e41dc83380b512de1a6456e907d1cd619d45d14e6ba0ee25bc34c907d15ba0bfc188822f0f1e02d4833801d20fe39ac7a88add03f60b2c5c08131006e2d8a735c51b0a722eb45db80430a060e6c735507f829e052c499824101922cfa83ecadd03d22eda34cc96f0d32078c5acc1e515f11a665ac82ff062208bc3c79077016a1504833850b032219c434c8553077a1a3c469814f029603245a64b5992de0bfc188822f0f1e41dc05a9067003a2c5456a850b03c63e64336859716b22c5c020817496b32c54285801d03c63e647b186ef1656147429f839b07462c8c594803702be2c3c0988b1292df00bc3c748d3848209c205ad067177a02d40178b00816b2cc400e81e3032219c43228b310952125c1e78c55077a12a424f8497094a053c0a5896f11a6025c05a80c916b119d611f8527008209c433a81b4a0cf41f48338b2ea0fb084410a8bbaa0f341e4120823d17bd41e6254849f092e12945a1823f16b1418e0a7814b01911e3e17f8311045e12a424b906318022c6c83b83cf174e08643c783bd17e941de0a6814f1ed941b60a6814f20d9418e83b814d029e418c10982151eda2c5272ac14f0296032411a8e54a0db061400d478f829a053c3c7801aa0c70bfc188822f20da05340a78f6d003641e483d877500ee1dd427d84f709fa05340a79062a0f741ec0f281df174541ee5db81d717ad41e60a7814d003613c4254849720f141de17f8311045e41b4254814d092e053c5978bdb003606142788bbb0422075c3ba907720f30f3c1b5507789f613dc27e814d029e01dc8315073874e07da837c07703ed41b60a6814f030e006a834c14d029e1e1c00d506784262c520b6c10d02d91abe25e832b0d5d41960498158a0c707dc0c2801b033a13fa82ec5570ac613fa82dc69f0d69414e30590518a9212aa827c119023e006a822c1c303ed40fe1519028a07b081413150358ac2155427f50318b7e171427f4f5789ea13ac2e740ad8a2a3d5c1b680ad02cd40be0dd8260a05b0cc43084fd5898a3f5210fc31d04d6087a717cccb1cce078471750298a2e06b2132c4d70c390986132830504c1087e0fe821ea04f162c811c34b1eb5073629b81cca0370fd407141cb80b6072a80cc321031e0a4204ac50f012a15da344c20d05190936344824c834f144c0d3500f8c4e1a7415c46898cd21a227fac5170a2618527eac3311e8110c61f4846108613ece2ec85df1f2b15942ac84fe9f2312dc19784d3068e3d0430e8f5b0aba3af278bc32f1e2d3e3e050809b003507ce0ca81f29ee709dc1544f5f89360f3a7a3c1ff01913c86288836c8c670a3c31986d69e3712dc3084f198d3e199278bc4b71c413c4e29981cc9e0f162c1a5825f1ddf016c1314ed38dd21af275ec52f1f0539e60ec8e789d1f071c062825c9cdf197c36b4e5787da1152716c05b003538862b48f409bdf15ac6f1c0a9045d376e29785e49b4b14d41c24d9981ce055a6b6c373086535a608882ba9aab031c1314d158a6a417a657c517034d24361db84aa8e13195c32741a5806a069233fc8d90126213a323c1bb04b91396030838686fb0df4272804f009a32ba272c37d19aa012c65a437d807e01040218dee85bb00b40d441b380b23c820b9c52d036902be7d98d6c808b0df468a867f1cde011401f8041008638847478eef0c8e3b4a022c0af1dde1c246ed81730a62011402e837d1a2a0e3416e8f17015e3bbc3848ddb0cfe39bc0b98531008a017482e837d1a2a008427286370b2e06cc6b48f130bfe3c6c76981eb053e3a3c291890c8e133b4c33f8e6f1e2e06cc6b481eb053a3a3c29187090dda165c486c1b705620b92384cf17036619fc73781eb1d1e148c0578eef1e2e05cc298804500ba417422c867f1cde35a41be8d150a7e14141d28f1b1e26107c7af80d9026a3882057c37d1a2a243400e80211bb6007c6aa867f1cde146478b8ed3053a02bc20b8708815f3fbc0d680af01fd24361be8d151e2e0e6c29084e50c6e165c7cd890d06f532267d58316990f016c14c490d884619fc73781b3190e32247108f471ad201147478f53056204a47b7890c991306cc6b481111da63d4c0f58e8e990f35a4022805b00b23a3c71081111ea5321628380230c7218dc7b185970302064c325832103fa1902486ce571bb51bf60118fb3201119fe1be8d150cfe3bbc0218f171ad23f1a33fc0450dfa19fa272cd6909c91bf678b81730a62011402e905d06fa3454011818d036635a475e900903f607dc33982991fe60b2c036803f1c41190629180410c9619040db41b383663af2320c275067a093434386408367) (ReplayFast.packedGroup 6 0xbfc24b822f15fa0f3c10a83bd13210ade56b805b15c22b9457c81df00ba2bb429680590076004c0da86790b2e1a3c376877b15fa031415b878715e2077c2968dad087a14145808b050a8a1e362978ffe8f0f2bb41c98af0856f2b6c5708aed093e0c1c18684a516120b7c22e842b056e26f23bdc21504e11c1e05980d28a3f05340a480210a3e3dec587467188ae3fc205ac0470e0d02be05780b5030e1e92322cb8115d102d65af80b48bdb12a424f8497094a2c8c1088bae816b1dec17f831120ee08a405780b500061e343c3907b0fba009c108893315d219c43228511005e17b403b836b0772263c5a4802f0f1e38a2499cb53047a2f5a3eecba3047a2cfa3c3c0b50f1a0c1c188825d0ef60bfc83b8229015e1f7427b8787042238a45d647dd815e1e960a6814f005e006a3c6c307062209743bd9077015e02d45918b17161a2c540eb823d029a053c017878f00360e2403b87768ef741dc49980af016a0c440a68307029e2d7c12e877b162e2c3458a81d707aa08f449e87a500e6006a3bdc31116be0bfc83b8229126602bc05a8003175605340a7802f003641ec3bd80770f1a2ef43ee477b8eea1dec5dec21107aa2cfa5d5c14d029e00bc00d82ff061a0e3c1c983911e422edc62e8415082e084463b8b75055a0a2c3c44b5f819e02ba499c0af029a053c4998185005a006a499cbcf164a02bc05a831105fe0c1c11480bb0422075c067825d169a08f4499807320d117b60a6814f0eea006a14cc02d20d9057e06480d2815f02d414c815f16562be46268c3500860e5400f814d029e052c7b68bb703c6084403680af0c76138c3478faf07aa41545a9415f853217b457c814f029a061c00d803716ea04c45c9815f026e3172567c497093e1f9e27086ff8292052c0bf469980da3ee40ba45ed86e20a6405a814d029e2cac57c8c4d17ae007c0ee80410bda31cc7b68bb701a63f6405784e31ca917b602081dd029a053c11f81750cf21a3c13882111eda2eda04bcf97012d147e011801f1629147601a903e883b010c7d68f328533107414c838f0a3a2bc41c98acf15d9147614c841d071e0e841cd8acf185910760a6814f1eda0a641c780b50a3a2b545808add15e208440f2900907260e743388aed15ea1a3c138823f15c21b9c220841c8a3b05340a783a303d20e841cd8c49164a315405d8c2d04224024338868f04e208fc5e7818702be006c5c8803702622dca20ec5f516110a6605a841d03d2180428e814f029a3db405a841d0c021bfc14c851f0bda2d7a28fc0b5083a1bfc14c851f03d218040a6814f176a0e943f3895300361a640fb4acf88b2034a37fc01f03d2053c0a5852100863ebc37e80bb1c8a1bfa28fc0b5083a07a4300814f0296147c00f8acf20ee0a64290804317ce3ebc05d83d30dff0f545de8b3f1caa032412d8ba2853307a4254849f092e12945d786fd0dfe010401e803f187a2f2c5a48b8d01b60a6416581fa959f107405a86010a3e05340a78acf16be3db45da4b5f83d21bf437f8041007a31945e98bab16a12b3e05a841d159e1682594c4f90af12b3e0a6814f0a623db42fa8b5f159d17b60f4821120121bf4338803d007e1a3c13882350bda418c59e451f83d214765948c091cd62c542838023181a3fcc379853f0a3a147c1d28b31159e11041c54c0d80da00fc6064e6b83d230240a6814f030a006c01a8b0f026230362f68b12981305340a78f6d162a2c8c5f3c0431f8d1b8e02786e296bf11041c64ae983ca402220ec60115ea2b5405a814d029e3db456e850703ca40247b186ef0a7e147c29085230bf62c245768ae1160a2ba4220841c8ba300dc2e84acf83d22ce45e086fd0dfe010401e8c8d17ce2eac5af496f92de14cc2978be692df323429b8bde842f15147dd412f83b62e9a05ac0b50c022ff205acbfd042e04bc05a802f15c902d60f381e1174e2fac5e1803516ce052c4b780b4825f2ff410b812f005e2b941d08bf48bdb05340a58443024d04be10b802f17fa085c6048acf003a2fe4572812f0bda01b2604c50700722e9a2f6c6391ec617d46068e6b003a00e401b8ba716ce064c142828b0bda3022735cf63003a00e45d38e6b03253d9e0cf8228825f05340a58043008200fc5f88bc3170e110c09782cb17d52b3e2888002842f085c5fc498383aa079c5f58e6d174d19060a6814901f9085e5fe8acf1636000c0a68141029e2fd400d8185030e13c45d38bc3004e141c29181db130614fc37786ed0de63d8c2cb8ff31f32064c10b820f1cd63c847d283a515ca2fc47228fdb0c8139ae20b841516ce0a2c604498389e20e3c1d0839306da2b945f884150c7a30242f88c0c8f1f05340a790328cdb091c823419189e615e205ac131170d000e3c780b5007200bc5d38ae50006079c5fe40038f1e02d46008b1b00722e9c10c802f15ca00740c886710ce619147f98bfd17ea0ef41d08097000601b205ac78f016a007401c802f006e419c5dd8afd16f2078c09b8c6102622e5c63781810cda165c0a6814b1fce049c60e82b108860b2c61c8f5317b502d63c7802f016a1e3c83f898320f9263e03d80969307085417f8311045e12a424f8497079e2bc41de84e1131d02d617f8311045e1e3c05a907f20fa08542548497005e0f3c57883bd01a639ac7b3898308b22bb41c98af89ecf142c1d28af915da)))) (q (q (ReplayFast.packedGroup 6 0x2efc02185210a0a01b42258dac8a3f06047ce8378869f0f340a4814f0162089c05d42458292053c59f83cd044e02c2060c3d1015e1e945ac805b01820d3c1228b1717962f7c7228bce848b0f440578b5900b603043d2834f048a016428f801f00422c6c591898316622c3c3718505163e104c59a451f8a4602bc01d83d100da18dc2cb864b0a3e08fc5f8878d1f5d147e057803b07a2148c03686370b2e06dc1588f9b060e016424f8c3d17321b041bd8c8d08463d6c2f44245815e00ec5fe8b2b17ae31cc00f86988183000c2a280af16b2016402d87a50076030412280c50a3d091605780130006144427f40c187a214bc0608c3516462f2c5c68c2d188a007c1d082451ff503061e88983003e03044a78bd717261b0463d40c18a360e6c5f3806d0c6e3fcc7cd86f30a7e14140608b83172214ac5cf40c18a361ae40608bc118d6324420a8c27053e3d5a4c1cb2b16262c5c59c839b0d81147e05780071306007c28f8b1e93070f44057803b0f4a2d6402d8059130626444a78bd720962e4a4c8c4f500061514057805900b600ec1e8849f060e0e6c290806d0c6e3fcc2cb8f9b0de616641bd853f0c3a14142d48be3173a04447f14983986a2c8c5e58b8d185a007c1d0806d0c6e165c7fd8c450bf616a462049718bf62d72012c02518ed0d3e1a7839b129f0e54626434f869e30d23d2c0af00ce017406943e1979e08f45a643d1800607544c183d113221bfc057806304a707544c189910dfe02bc4a783d100b6017c188849f060e12944b881e9186a2e4c5a989bd04a61e941318c7308ba31ec12083e0937b30d41ea8c4c92e3260c1e881d513221bfc057805f12e126464c88bfd03ce2e9a4c8c1e903c62eda4c1c12f03aa08ec5728af90dfe079456e425383aa0f44299894f04a625c40f481e317262edc28986ff015e001c0d5829d02622dd24b8c1d5170e2ff40f38ba70a261bfc0578007130604c45b3494f982e07a45f546ff80621bfa3d2c311060e057477781d2883f107c2ff8bbe8e0f1e943838af88f4b1e945eb81d9176d1e960f081e717451c1e57081db15b91bfe2898227035119b60388298825f19b40978c168cdb04bc3368beb03be2f1a336c0550531032e06580ae825f04bc015c007005602ba14cc0d1015d04be14c866d0f4a061c097466d80aa04ba1f0c42b13a104be83d8bfd025e2f0a14cc1d50622127c18385131f0206ac0d4829d044e02bc028805504ba0a642a283e10ad616540a0861c87c3125c2528f651fde0eac2104299815e014402a86ff07c2015c183831104ba19b40388da90ad60a62336c0af00762c6c5fe8bf11786301403d83930cd91bfe3838b4687c30f845fa42998e0e41e414c83e1979e077c62642998dfe274a0a0c52f0b25000e628814100060344597414195fa26f40018b2f00660a645dd8c0103c605045ab803d004601b431b859707c230e437e8bdb1fbe31ba37ec14d029e061c031801a87c30a645dd80231802078c0a08b57007a01b431d86a7029e000c597803302920c4417f822b01620ee41ea83e0853305340a78f6d05322e5c4c88c008533253c61c86fd05322f6c082814116ae25c46004991929e30e437e829917b601640298b5715fa0774083497186220c1c05983d5047a019412e80711385253e0308b9700ba2d5c02b8afd00761bf414c8bdb06220c1c4a78c0104ba08f40ee893b074a04d4630494f96ae1bf414c8bdb00062cbc01881d518de3074600823d0c7e19e433d868f1fe609c4036820b0042398414e8b788dfb273c83b805718720e4c63742998dfa2bf402a82988dfb1bf40a6814f072a30e40318f6c8dfb41dc02d805500c62d5c37e8c0115fa31bc0f48c3918de148457e83d500062cbc4a78faf075a008480a8b788dfb07ac60e4141800603345974003811a25c45ab8a59159a264457e800303ba3002001cc6f13222bf400f804100da18dc7cd8597000625c45ab814d029e148c0db8f6d00ba016461c8b9702220dea001c99115fa007c4b88ad302822eec63783a103ce141c0018bdb00823f0c03686fd1909000e4b88b57011a016c0014acd97b6016c0574a599322273e4de8afc932325c45ab808d132125c60468a5915fa25c41ea8c3900ae000a4b8cacd17b602cc2548497011a0f3c18882ff02920c1c1178c0104ba08f443989cf012625c2566ca5915fa023402a800294b302cc0468b58937b0e84637499180a2000a4c7c05d20c5231e0f08fe28fcf140c0f0853e8fbb127c1838f5a8f1b2fd41e98bf08f0f253c49d80b9118d1dee5a9839316911bfe1eb83d518791ab60318de48a87168405780070d5a2b3c06986ff00e2150c17445a587aa24f22a1c5430b4a3c82383cb5303be2d0a377c39314b11ab624f84970fce02bc02d80590026001c2a282ff060e0c3428882e90a861bfc2d2836f0ad60b9c0d482df0f1a0ab22d2c51105fe0c3423c841506d60ab42b581a88a8705340a4901087a30f445e181e917ad0f460ee81e117f90d3e1d08c2c856f0e5472242b3847e415c0ba423b815e1c1c56b805d15da016c570852d03060d4c02c8adb159a2b54572801302822be40ef82b7047608fc11b8b0115e20e4c3608b090a5e1dec2a885450a223ffc27f8b050b4a14146d686ef0dda1ba42cb8f9b1ea6396c15983d10a860d3c356477b95e22b9456a84a90622) (q (ReplayFast.packedGroup 6 0x35a25c3c3f50955092e0d7824a970719945c0c65102751c0e13b8702967f13342318b3e96f3379c55c4a5994b20c5a5bacd7d0432357a5b9c4d902ed2d9e25780e908de10225b1c4d9024205da341c6830435155e2c1855696bf17541f4834f899a0d3a384c709027d2d662578b5896a32d4471d8e7919c92d465a881e103ce388a5aec4af063e2d66074815696af088c1534b5399063af46d542a3864e0a8c113816696a332fc0ed8cd0969b03a47954b4986de3fbc0198228968f0c9c2e2856f0c1d2d0e0f481dd1cf92ce659c8664967f0fa41a74b3d89ae408a59cc65102792cd6185822896631a6c32a4b2f80aa35720e8c05503a12b4e1a58ad29657042c15d47e7897e1f9a592c10505bd016e26d834d00b52c365868a3e964717843104b1f86562c3a58dccc502a5155e2ab8e68962f163c7be4ad38b1e16345694b158ad608b2589c2ed04912b862b48fd480b7016c5708932961f159c3094b0d92ca06c44f14b0983162b52582c48f1ebd2c063058203062d2bf60a682791e4d087e10f86838d06196a57cc0ef01ea006a578c5c905552bb62678f8c8da33c740b8405b97621b4402d80ca95cb1ac43308e4d15351a2e275868a95c3321c368805f02ed2b76088813a95b70c2c17e831114612b6651c810d11ed16ce13d85b283530a9c154803503512b5e3cc84fe906320c427f4ad584f2006a569c3271e4e3ce413d84fe849b39341a0824c959f162c2d0478d8bbe1e32566c007005e0e341d64a5987620ecc1044a319e7228c418b49cf86760cdc47b4991867226420e9c05b03a5270e17389bd832a07da4c8c337137d263e13d8316930713bc27585ea92e30684116496f9e3a0d424a7c03306dd04ae00a812a927f16bc27f493d810a0822149c293062d24ee2bd893389b60d3431047e781f2059a3d2c58f09fd1e362ec84fe8f0f0cec0b8477b8b1a39a2386c3c911d51c0e1a28316848b19ac12246eb822a13340b7419b833607ea373c205057919760ff865c849715ec12546c5831a07ea35cc1ff04551a662c2858909fd19e629187e6883b0e6420e4673872635ba336c5211b5902b628a80ac82db13340b641478646366203ec14700f9138e19284e282e7013c0b9464b80a63f5a05ec0370179191e0ef8fde809b013435c40c18a260302014c515005118fe01c87028c73131481645ed80c61b9a2d2c0391cc1147e1a5858f037e3cf2271c4b120c912362588cc520c9107e7b28fb504510f8626983470c3902b61b384c301590f262c58daa869f3e140b742bf899a04340b742bd8686191a122c3af095a123211dc25f04c601fc71641b580b63f320c0c5730c25035e1a5858b0c35032e1a68fea818300c411381ac807b0f0c1e484aa8077143c10b402b857e0bbc15e4029806e1c32012c00707110076014801d004a08ec001802b075a3ed2015c01d00522be4572802b15ae08ec1e880030292053c01d86fd15c208f47ef8679079a1a3c058820b04e100ee019823a805700740608029805201440654029860e0c44012829900aa0974037805707a200a46188bf916a22f4c11e85a5189100a6014829900aa01bc0298057093e12940128455060e0c4412e83d1005630b40c08b91084e24fa015c391073a30d2014c02507a20a64188849f060e12940a5805700e20154029806f04ba115449d86eb170e2e0c11e8b3c804b00a40128057053100a601e83a5004b00ac00e8029004900ae14c802b036a00a41e8800305fe0c3402a8051069e00ec5e58b491fbe08f433c868f04e214447fe8fa51f6a082c2f68417035206b40f882a8807706d4028803b1ffa25c201dc3d1005206d41a7830700aa0c44028825d00a600ec0a5824506a60f440018393179e2e442888fa51f6a060c7ef8417164a19dc06b8b72869f0c1c02a831100a209740a58bf117ea2d1c1c9824580de1e1a0dacc35003a2be45fe83d106220c1c626829900aa01440da877b04ba24cc1ea806f127900a63368028836b01540288bd7020e2d4a014c38f003a0f4411d8ae515da2bc40148ae1020e033456b418187c22fd2014caf915da14840c3838f07a2000c0a68149029e2bc42888033079a006c1b780b10076016c20b820b044e2b5c56c8add07aa00a428f40c1819a08ea01ec01d004b000c7da823a803b000c060801d071e3ed200ec0c1003a2ff41e88003029a05240a7851100660f347da836f0162082c1138bb7004600f45eb81870dfa006c61a803b00b6017c0368b53172618e431b8f631f363e647b086b90a1a31cc63d896f004900f60118067008201b431c86371ec6165c7cc84e30a1a1b140da8c7716a608d420a898f0759007606080330182000c1e6834f0dfa007406083d10292053c058820b048a06043398ff300da010401e80cd16850916001814f029202c411386fd07a22e9c5d1804100da18dc2cb863f048a192a00ec34f0182000c0a4814f003a008c0108511079a3ed41b780b1074a089c5da841f16c509161228235131d0d3e060806700060d3c00e802300420f340a4814f0162089c5b185111f6a0dbc20b83ac869f1a6401983d1000605240a78c2d008601b431c8f63079a02c41058181069d1a6601983d10d3218e40368043007a03345a446999ec6019c1e880030952052424f8497094a053c28883cd1f6a0dbc05883ad082a082c1138181175e) (ReplayFast.packedGroup 6 0x3f0c61b852d17fe0b6457d804103aa06142978c7d0d822e5401c8b2d1ef618dc2cb8f9b1e7a06dc21182b11f452cb602c801f00422cb47e78b76820f2f645ff860b06260c24303825d16aa16640838531186d3f061c782d915f63f047e68fb99f7230da7e6c5811a2a2f6416c8afb03aa12542518e370b4a0a7c14e8ecd08413f0668a8bd905b22bec0ea8b951f8230dc71b85a5053a04c45bb4fc185b22bec7dcc395189d38de7e1853118ea082c02082b317fd345616c81f89623007c0108b108ce318142f88fcd184a105427a42d983da07c47dc838f1fb638dc3388d151f820c3c18482d9093a181c25184550bd13f0631e8fe28ce33f6c7dc81f10ce23f047ef46719c6e3ee41c7849d094619c471b8057005a0c4c253830f0946061406880cf0116006c0718519017938de7dc838f1fd638dc766c44309c938de0f88c151fd63ee41c781f11c6e3f6c1ce8ecc9fd73f6c7dc81f11fc730441c98c129fbf30441cb839318953f6e0f88c1a9fb3033c5a54fd78a6216627e6c5f918293ee60f88bef03e207b40ea8fb918353f0e3058609030a146427f4fb98c16129c18a849d092a06147dc8519188a3f0a7dccfb90c1618240c2851909fe14bc7e1cfc31f8f17e46154fc3982a3f066158ffd0be230927dccc1118422f2421e8c129f5f084c7cc4d33842634ca7d6c5151e3d3eae19d831b04ea0d4412186b09f4303a412a8b5895a7181c5694f9d82162e0c7c64bc1853e2f022c9c3271e4e2c042c94f9787620f3a7c2c2b10b2e3d4a7b0c01f1ec13dee0208f6183ba01b279ec52d1f813b2e05d8ecb051637025dec01117793cc6054822c9e3f12cc2398f1e9d0b051c81082be9cd3156c7344ba38646055a377c0490ddd1dee103877a8a570c4400e855105fe08ba11dcba30475013e027852a891b0c942464d739e62198a63bc1e503ae3a125fec14d17f9091e1238d731b1e08fc6bc424798ee091c73b4f33864a0562798c6571cc13cae67081d91ce93c6619d82be9ddf14e427f4ebd80660daa4a7c3cd129d391e72384529cab395468381df19b11286250849308413ad619586149d13037407e4cd783ae078c66b4e5b830a396a73cc4c50c2939ae5a88293178b2ffc57381e1178932366468bee8fcf0ca43f3426987e209a26bec27b1af91c0e0a58702991b2bac0f48c1a96872d0c6464e61863e056272dc1890455353610982111a9939560ee81e91d0d38662ea8e189c8b0c94137848c9c5b0cac818861496872d0c71681df19a538b65a18cea965313bc5944e298ac2159c1b74de59eca0aaa13cc0a3003509a613c8268832313ac0c84dad8252038a6ccc02f06d535f62e08e5e9adf17041564d698cae138a6aeced51de60e6c67e4d3d84da2d4269bc51106cd253e288894e99a30c7c18e886c85270a5c14946f78c0e09dc37b4caf995e33440ed81e719a5334666081e11c4932be7248e7d03b233aa648cc91195e076c0f38cd8995f331c0f08e2a9923398c68381d91d0d32367388cdf03c23a5a644c6611f193216194814915ab3ce456a831698ef090411e8e88848f091c75a44f589ea13ac2e448cf9a7a086471c48c3919e231413588c2919f09b413788ce98e737e467181311b7104ae007812a84870d040a2824297230d345c84c6f867624aa5f8c14301da2fc45e74c6b86820afa06fc14b01be05da632c4bd1f121842630c469170304345c182be8d4716ec5c042438cc21a6c351816b04860ae25d7c42b1bc12ce60868b3895b32ebc56c4b2b867e2caa62ec5170b95037e06f831685a7005413e8c8881bf0b4c06f4bd7866e2f5a141c1ab002213bc141493f927e12aa0d3ccaf034e18325c8c14b0c0e3ce45c8495192a238e206fc0df0b620a0a5e3c33f178d31560b3810304512fe60738bf898a309d45c04c4d86360a3a624c20f051906fe0df8652846f08dc15c4c458a6a3e82595c6650d3e2caa620c1fd0642189a595c275165530f62448f8c98731a4c147421d8d02189c144821c8b5b16b43d24c35865e0c5a618c3b1028130b628a85ce984f08a42a28c1d8a2615d25c0c32317022f3a043c087076d2d4e1a6860702963ce47a0855d16a5303604682289813019c0fb4add88d22b7234bc32302861a4434b86a30c62121c0a34c059e7e051a600c1bb06863cf25fec60905020c5a5fcc0eb11552fd61978180978706140c381f4970303b45e14b638ace18320b9c35302e52c8e19b8a408ca707d432981f88b733cfc0a945b7868e2c8a274c5b70b7213a2314c5bb051d0a1e1a28b6284370a1c10d4173809e18a40b9425597021962042c25501092fc632a86590d461a543444653805a40a217bc6530d2d083610682f697d70cec1a84bdf8a262f7a5f3c27d062d2f8e0f38e9697bf00b40d54bdb8aa2168a5ebcf3117a7416c1a84bcf864612bc07681568dd70cfc3754bcb8222276a5e3c115099a0aec78c816e97873cfc1474bc18062359a5dfc5d515791e962c687a4977b001c07e42a7855200d41534bbb8656171c25e8614976f0dfc1d64bb5866e0d425d7c1110216247a5d6c4f909e617aa30dd0230c36135c5d5c5370bd52e9e29b81f8974706240c3825e973f3a6471982191a6d2e760df82609733182c80f498f8c12263a5cbc26304ba2e4e299902a810b02147d54aa788de2a9a5c8c4c10c26156c5a94b8d8baa))) (q (q (ReplayFast.packedGroup 6 0x11c0ee843d18e90136023804d06e22b9c5718b0303be10f21b8c3711f8614ec0db8059039e011c30380430a121074240806d003e112c37f86791805120631b8f850901112e58e843d166510760db805917ba2f8437f82b7163101360db8fc300b2073c29786710a12112c5ee8be90dfe1aac20e8bd5009a2f22225c059039e14240db88090dda112c5f746ed808e1bb47bd48098a32016401086ab0dfe2dec0c18c1e8ddb3f0c29780470c6e165c7cd8f531e7a17547d18c2a8d57146402c801f1622060c59046719f8614bc02c81cf16162bac14f8670836f3f0c28c8059030a15440db86ab0dda202457746ed95ce2bec1898309020e14c4571859d1606097c0ef86ec901301640db86ab15f62b9c302860710122b8c0ef896c901306dc35585510a32182c30486071f76167458186e987a62a8a355c0590c7e154418983010d551af61fe8a8c8b4f169c31f41b78aa2168c0db45a781523d920dbc1b700ce15442d386c1075a1af22d3c1b700ce154424e84950d7a13842d346bd8a32011c02c84a7092a128c7b2858112a60f3c6468bc10ce7060c83045a7836e019c02c81cf0a3206141d681070a12258a2a0c183084106de02c81b717b618fc2a88313060208bc0668b268a13019c1898315061232340f48e6a836f2d141d280670aa23f0c28d80590c7e011c1898301045e16740db854103d207745ec8537191a2f04284454180b218fc0548fef08f2258a284cc3718f231d463e8353008614241e985410b4e0de44048ed2836f2d142a8859d00b218fc1898301045e0e940338fc30a36073c023831506122fcc6038bff06a6010c1e985410a0619cc1bc8809191a39ac35e8bc10a6e06dc3744b458aa2016431f84a7092a3d9405483ce80ff0784291807e967708fc59640c18be217fc58580c115ed2cde2ff8c24965b07740208e4f1ef52c9e30583130612181c2c885950a660972579c60b0c0a30724e9c04907aa3f82355c0d1045d19e621e8c7e848310945f44183806a39b2023c183008e19e47dc8afa830719e40238fa715e60e6c6174047830619e41c780590c7e3d9410583090626014402a825d0602181c6f78595008e30bc5a58bcd17e630fc1eb86aa808f0c24189825d0c0e165402382408d5708f44e9424186120c4c12e8bff0c0e16543558bd1168a2f841ea824113a51aae30385950cdb19b45a78b5b047e0f4c4e9466d8c0e165463a823d07b2274a023c39317ee2d3c5e8804718ad060e1c7866c82e7060c0b94679871e1aac16c86788ddb08fc4a142d980b20b62355c6ab0d83061428c810717b2016431f8bff03ba38da355c38f074616042fa849d030a125430584a7062a14646228c6d082a17ec649467b8c16129c18a849d092a061428c8581188a105464785f11915154e2a085528cf3061428c849d092a182c2538315188a2c2c57d8af3071e16041ce8af7082a19c62f88b068cdb01646ac404783be011c15942d980ae3562083c60b0c123bba02cc059020e07ac60d410780b23f0c29b81eb0ce230aa02ccd15020e016436085fb17c90306304860701810a7624e81850a32125430584a7062a31145f486c10be22f92026cbd10d822f94282839b00863f0c01c86730cda2f8437686f30a5e3e6c7f98be9009a01b45c2802116ca0a7420b8fd280b30b6468a8059020e1b042fd8b06818314d422085e480b3041c68a86c11676345408380590cf63fcc2cb86ed165a0e6c36086ab1e7a108c0208f610cf2041c0ea80c1020e34540ea860705c22e842f485050be219b462d40c1964e19b42828b3701823202593cc5301822c9a596c0590b2e1bb408385231a2a0754304860516c22cb42fcc5190c16129c18a849d092a06140ba8505188631a462285f919252d8602c85970dda19ec7f981070a4634540ea81850d8214645b08174972b17c40224b618082140c2828b611816310c64083a11ec20e947da8b3682eb05d41d0853e82eb182c2538315093a12546178c59188a3ea202cc041020e075402c838f07420e6c5fb864702ea315c6178459169d2d862828c58967717ec60546c18c1218145964059820e345402c844b8c1218142fd8b2d181506de60785a71815016602081070a4634540ea81751676016414f829d19162df4282802100ff14fc2258f7a80b301040ba864716b6146429181b70562182c2538315093a125430381850d82323c6228c3f09023d8459980c118fe19e43768f9b1e7a04445cd805900fd120631b8f9b09023cf2360c04102ea182430285f10d8101fe02080c100fe31fc7b6867901b21bcc5be8ff320e92cee08386471f8607542918041036e345430486050a5e2e547d18f6116762d8433c85f117423dbc0608c5d166d3dbe304860518ba32025d0c5190c16181414f819519022cdc1e6857896c3041c0ea8d150a4601040db86471f8614bc5ca8fa316761bb47cd85d51e792cee0208f6105622d8459d806d00422dfc14e80c1008a19e43768f9b1e7a108c0888ba100b23dba7d1c5230c12181431b8ff31f361bcc79e853f0baa14145968c92972b3f0c29785310c12181462385f118862cb614f8c5c8d83317464541079f82345416c8afb17b201045ff81d5020e31d40ba867b05663fcc105806d00422ddc14e85a4820f313c7e08bd903aa182c3048607030a041c360853109fe164428985a28d83) (ReplayFast.packedGroup 6 0x12cc1594b9b81d203ac38f4b85896e1c3c2b38f5e9707052430283311e711c5e3c480e70e2d1e163c2877f16ff134c813454f899e2a7a249c55509263d6c247849b1e820bf42a7449385f20c147a084930a9d2df63c68f7896f717745a242db83760b6a5bbcdff1b8204c46744b7184c6085c12e4b5f88c22d7a5b5c6630cae2d72599cb330ca92d961038e6896c305f451e4b5b8bba175c27f494583fe25125a7c1ff1e92251612e8f37128a08a25a5c46f1f412d1626b8618967f0cec59dcb8302dd2cde1958610966719847264b2789a612dc30e8b191eb5100e25780ed08052c860868b3e844b088c11283168ba312cc27084990ba2108258ec4d30b292c662978f871e8100ee01d85450b7a15e2588c05d070d2c2e2a2853109fd2c1e2f586f70bc92c0e019894f06de145430a4af38a8e020c1db4aef871213cc1db4aeb95d6363c1ea8ee295d70f4c1eb8d8495c700bc1b44a8b808e07940f48ade92df3104359495b9eaa07da4a9c23f0e17007c596468f808e0c4c18082291f6a1a3a322c1d703c62b8a152c30b05fa0a9213cc0390c7e355c385409f83ca08443224099813a09e203fc09f0131016603f8058928b144c10b400b80163f92469c3491aa9215e269861890ab0d1c7ad4809814a08a237fc32516b11be67258ced03c63a62360cff70d8207940eb8e7c8de308641088eac8d1f0c4c34746ed8176335c79546e983c6075c0f28cda8dc7389471981dd19811b0673881db1d2d1af64b78f188d5706b40fb468f808e08aa346c31f1f4119ee5ac80e90e11142e1a5850a8cf303ac7ce467181ce04ea336c5671fa917fe19785690c1d17e61978e208a83063c1378e3288072f3c73784028a373c640868b82849b02e4126450b8b16098a261c5690d710916267814507d2091478c40a78986029c0b345098662059a24ec2750baa2f1a24ac1ef205512062588e8488b71344229443d896e3fa220ec1e503ae3a1a0c1c1831d3d0ff6268845486e33a8c71a82191a710b662858fae858b12dc159c4d109c10a7671c82191d6509061088d5084671be434641cb8cb21b5420041b789a61c3a0c1ceb7085637e20bac0d11a9602ec1088ea8820f0b1480140c189d613cc2bb407f81d6039c42b4059928a03a442a4051842a0aca026cf411faa12dc0bf4047808e01346094047809a01640e7829f18b201447e180470a6e3ea2028c04d189d011e0268c4f008e013402c8c5b039e0a7c2f88c58808f01640e7829f1f8614bc29a804d008e2fdc6178c5917a2313c62b85050dc5013602c863f008e0c4c1808607009a01441d58f651bde29a2028c0511f860304083853702ea0164023807f020e3f0c297863f036e060c1ac82d712a506de02c860712b5060e7e181070a5e14d40db81830b422bca0c1cc3b07a631fa0bac17517dd041e02880c11f8e3054060c07f009a146402c849509463e042a0407f893a1464026845b1f4a128c7e1807f0a6e114c02c863f1fde182c3048fbb05ae03040838aa90396319c6108f810306322c1fe8b7c83971464026845b01820f4c1eb8fd8820f12742518453020e0f4c1eb8c111866311c5a58429171e0b2c1194107987e323c2128c66818314647f7807f0c1618247dd80590c7e0b5c1b8407f9fde14640268fa508b6016431f807f05ae041c0608bf3180e2fec1e98bef151a3e040c18c0b07fa2daa083c60712d5030602c863f00a23fbc03f82d70a32013422d8fa503be05d45e68bd517c23e040c183d317ca1af45b2407f9fde14640268fa500a206dc02c863f0c0e01fc6318bfb17aa15ac0ef896a80ff127428c804d08b63e942518fc30a5e114c7f78051036e016431f807f020e03040818183166d01fe24e8519009a116c7d284a31f8614bc2298fef00a206dc02c863f0c1218142e4807e820f127428c804d08b63e9425184531fde01440db80590c7e182430283fd0b92041a0bac1df179103065b88b6b16f62dfc0608b64820f310c6408c0b19262f94060c56b084a077c4b0407f8bfe3204605856b12ba2aa40ef82411799014602681b71f86016428c863f092a128c03f8051075631c462f8c1b1f02060c63c842116ee3fbc1fe856b0182041c0678b26820f2f645ff83130612097c63a823f13b1030662f8c370c16182424e84a31f7614dc63a8c7d08a60f4c2128a8a80a33d94026807f00b218fc01c831306020c2403c805100aa37bc12e8b2717b22ffc3368c3680ff0e9c16c404d809a030421e80c100b2146420e8183039e0a7c0268fc30a3618fc10580470c1618240c2810718862dc4282802117e607a403f8175179a1bc47dd868f187e09c44698131046a2d2c5c782cb0395041e0c28519020e107414e8fc30a6201640e780c1030a14640838509083a0a7c02681b70a3618fc1058047008220240368ff30de617e429f83a50a0a19ec1598c0a818301640e7841d053e01345778b0701822bea20ecaeb009a3f0c20e85391821112e0a8817e887b1b0461b441d809a06dc02c8c1f0dfe30447e1851b008e14c43558bef18422cec5e4404d883a182c3048519009a3eec30385a1087a112c3748c748897016430381e912d510f62d086070dd2301a20ec60b0c1214640268fbb16060f4c2d083718c0e2a8a026c04d17fe3f0c0268afb036e01641b8852f18e22f6463e86ff03ba1aac027437197b2)) (q (ReplayFast.packedGroup 6 0x1dd41358351091a1ac43bc8661161e1d6478c832b0eca1df2404c17d0efd1fde71787f71d16076468647f783ce076c66e45cf8656173a026c17d00991e6627d84f709e213f441847358e6a1e6424687f6843f024c10f84e2812f01ec04b48038c0e0d1c79c47d589661f523a3c3ed08e6115a371c3490ed11ae60c381850dc61d1c5e8419983321ae23fdd0431c8d073678981cd0c311fce2d085450b45067e0cf8b088fdf09f480d47d9866239e23eac47909c11f1e0f780788ce70a7c6b3402d805a24d2071c2cb0582038a0f8cf8103e219ca3e2c14d1f1e14aa39cc34303fe09740e38605065e1ce47c7814d17cd1ce61978605068607fc2958f77169d1bc63788d3a844b011c1124553867e1ce2281c5030aa51efe1c989d28f230c143c847bd96c2222a1e3c3c715e51ee60238ba48f6b011c56f47b3808e2ee23d5c047175116b61928bf0843b0c8410e42d3829a0b4a0c5c18b0b591e9e1968c548c370d2c30d47a186362f5a149c04705251e761978b528f230c4c56d478b89ae3df45b28b5a8f13135c5ad861c86530ca40534573865e15cc6f1473d865e1cf23b6c0a916291da63028c348ec30d2c18b4753865a202204bc027012e3e623a3c187030a1b8c0eb81e319a51cf62b48e5a81f7061c0c480fa89870cbc26142a185420b92391c3390f69172e2058fb68b930d0c16f425f99aa076c67a4159863e12c40ab40fb8696097a026c159009a03ec2e484f1001a006427e818501fa2bc207dc04d02b213c4006801909fa172c07d8f1f17ba1cf22e4c717108101360ac88411bce0b940ac88411bce003400c85c90f2a03f4391804d05cd172627884fd0f2a172239ec7bd1b911c8e0c58185209905660ac87c7104e1cf45f780e70a361c8a396c3e90805056641388410e7a1cb4193828b0eda1d1c0ac874f8caa198478c41598ff612c418f8189030a30340ac47478e5a0c9c0c48185015208a216dc2e105b51cb6420879d0e8e209c39e831f107a2dfc3d983390e591d1e135883d16fe1eca396c3510d62198478c872382f61db238bc4b308e63fa2144c04d02fa0a245e184f109fa1c5c2e582e517060d1c41c4717809a05f441a8187030a2f0c144829b009a0a8426281670e2303440fb45e584d60d42026c289178613c4009801909fa01342e582e10bca05a40bf812509e213f42e487b90b9517963b6817b10690a2e0a58bcc809b0a245e184f1001a006427e828b0f160134170817f0b9e03ec2f287470e221d3c3b080e708d21dc43e284151b7117965e1804d05c21e243c5828b0e2e0cec00c8013024e05fc2f2834706861ed413583510d62198478c8e4d1005179627b818709fa062c0c282df0bca134c7ad872304d61cb478c810d08d219943288731981204f2396c8230b161eaa391c33b0026061400b83510d621acc33086571e321cc43df8823091a039c2c587f302a61eac06488030ace02e45ba404d8f160a2c1448bc30ea60b9414d85c7009a1c44391872d0e621ce60858b5e809b05fc3a9804d0e721d1c3b487708f170a2c1448bc302fe1d94170829b0b8e1d4c02687390e8e1dc438887698f8a1f0239cc6050aa2007479c800d0ed238a439c4769863e1da43d387a106961f6438f881c8ed31e2c3c88bf30ed11e9e13587c08f431e8438f87a68f830c7c24683510d66195c5ae8815161e1fba3b4c10b1f411d9627884fd0f2a173a145c14b05122f0c0c3818505162f341a684db0536187417282cf02ee033c0fb47058f3209ac3d7428b82f620e2144c28b02f21d943c4800d003206140bd8bdb0f321f0439a80fb0f5e039c0a1833904d607f46d38b691b7a0d4414487048ecb0a2c0bc8bc305c205ec5ed87990e6a1ebc18e826b17ca1acc32b8b5d10221abc41a475989822d8a3a9c33b066e1d4a3a5c26b09190a2e14587470eca1db43b8876902fa12dc3e28b6316fe1c443ac874b0672123212fc58b04bd1f1613587c48f93134423984e08f8b1d2c5bf87688f2b11cc5d0428b851605f431c883485172f0c009801902fe0a2c17081250f2a1ee625984f709fa1abc3ce87d5108220f408584d316fe13843d9847304d617ac41385d51bf51e5600680190316061407e82ad06320cac39e87d510321c7e0858b4a851705fc5e1800d00320b9407d828b0f7a1c6c38f846f17e61e54406471f97861ef438d87890032003407d82e50e3e1e546f3879e8f2b00340c280171bce20fc3e488411b7a36cc25b860d0422159c0588d268e3f061c0c28731101a302433d471b88d2146a145c7890032003407d817f0676004c0c28f1f024e1c5c3dc871f0e623c6408684690cc20a2c3a087390d621374813835104d61c6a38bc71717d2146c3ca47b99e3e12cc3dc80e717ee117c80384208f731efc78c86630f8e1f1432b8b6309c61ee25fbcf1f0966061c0c2851b17ee193c32b84e30fe6209c5b1882297ef302409f4bdb830e06241a48bda8f130c6c18e87888517368470b828b1bd12fce237879097df11a44134be988d21e525e6c607069a3ce25cdcda71a4208646dd47bd97362f343de4be593220d42284c4c50a111f463e887650f5e042c1358df28f931f242dd881c97c3102c1e54bdd8f8e16ec40c4bdb818e09725ecce2b03be398a5eace4b1d3208446a14bd199be07647384bcd81ce1cb25e4c13719652f0619d87709743) (ReplayFast.packedGroup 6 0x16d439384030f6d0f7616b8401015a1f6c0db87ec85af05ec16b80ad06ae1d6c1ee87730ede06dc587875908be0bf4198832b1cb216d42ab87130ea2161c09784030ebd0f763b582d785ae05f439584710cd61b84402879510010b5e23584cf05ae11c439d83dd0f2a1cbc39f8b0f06620cac39080eb1f3a1c946f3871c87bb05f435442d788e211ac37082d70f9a11ac37082d70f2a205a16bc31f099e0d4c1aa86d916fe102416b87170f52393405c86670c5e0f6c40d857b1cb22c3a16bc4cf067605a41a983550f5a393405c86670cc218bc35883db06a215ec13582d707b91b6640f866b0db111b6268874688d702b4236846b0dc21ca2236c0ad08da1fc42598fe90ffd1ca60be872888db117c05687f108e611b236cc795105911b633587f488cf00cc79140ad82fa02b21dfc385070e13ac003836a815b1b6405684010fd2205c23687d0815b05ec0be80ad09a6409c23383bf087a1e543d284010fc21d5c3ef87a30e4e2ccc5ae446788021b640bd874908ce1f8423187e28e930efc056843d0ec5119e2368467101d1d0e1c28da50f251b6605684d3077e1b62056c0ad0e861e543b9840910591d0e05684b3077e1d5239dc17d0e751cfe0be873e8e6714d4157471986d20d9c0038d60815b207c05687430dc2100423687ec815b210c2008331015a18e21dfc719077e20b422f866b0f3d1aa63358732877f20243fe88031e2e134c813871908be100423e817b07ba1aa41df87cf0ead1aa619c833b0e990f763cb866b0e910efe35784b106aa024c271865b0d520efc1ee88050f763a143ae480b86721d2a404c17d0e32117c399866b02f61c4a401c71908be20a4335817b0edd1ff622f87190f9b20940bd866b0ed51e4e2c388568ec720a4335876e8e3311cc22f871902fa1f4238cc47308be1e4c3e687190e3b05f43a1471989a2379c813817d0e4a1c7419b87631e2e05ec38c8713063a09ac1a886b10cc2393439547cd88be1b823c9c4d1103e1cbc6f390270f9a1ea419b881b1e2e1d2c3c9472f82fa1cba3e8c7d10e751f5e1b38d370a2a18323e8c6e1102d1f3e22f84010dc219ac3f084730fc51f2e0bd87568f8b0c7c66281468f5f0c1c17f87048f4b206c23687638ec61cfa200c17b08011d8e370881a88031e94269840102fa1f54389875f0f5e1d8c3e0c4610dc11ebe2008477087a1dba3d2c4010f3f05ec3b947998b76100a370c357039712bc07481cb16b912e635483c0880312e4200843d067612e425b84010dc20afc159882c8dc305f43a184b90cc6195c5ae881f0d5e0d643e587ff01ce056236dc5b516cd1b4e39e85a089731004369882909a213843ca84b50972206c3fe873f01d2056432a86611016133c7c687d71bce210a369c84309a61004270817d09663c6439f8b6b103510262668f1908d2199436e84088cbf175419f8115069d100623c847708be197c36984010cd7133420486e10cd63c62200c80f1052100425684af0fea1ccc1988b0f1049197e23c847708be198c36d865f0906102440784af10521ccc1988f8d0f9e1e34416465f88f211dc32f84cf099a201232fc6db0cc6117c204880f1052100436b865f105a2d747c687330f9e0cc43c6c3470e09100622f835707fe10042da80e90c721cca204c35706a604342174405880a1214204478b883a2f6235dc2771ee60ab417086ba8f13051c5988f248f0b156c0264615896e1852378cd4d0de11e0e0ee81e31c611e062128dfc8e733de439c477f99ce3b0c09b8dbe8efb05ec4814779818e098239cc933168a04a20f6c1ed01ce03ac44741ed90f603a44f9402d83da00b2006c00d0e711dde00687c48eeb00343c44771801a1e2a3a0c00d16f91cf60068b0a8e6b00345ad4723801a2c62382c00d164d01fe006807e8133003404c41b3801a06ca381c00d1c591ae6006893e8d3300346324673801a2be2293c00d0f4913fe006878c89fb00347d944fb801a3e5227bc00d0d3113c6006904e85c7003481a42d5801a4172145c00d20610a260068f4a831300347c74187801a3e420c2c00d1ffd04be0068f8881f700347c1404d801a13fa00dc00d0035012e025901c80330b5430840178a4e254a009c0390ce50036006804d051207540c38189030a1b0417482e7107e1e6419586f7096e3d040978706801b0134006832b0ee90036006804d00261c8c19c843d01f61eba009c28903aa0134587800d0e7a13ec27b84f10026006427e8017087a03ec145870515ae1cd40a486b910060b8c09287d08d730134006828903aa10f439e870503121abc408846f1d2a1bdc1734017801a013439e88390f3e12dc0bd84e109a21dc2006c6b9009a1cf4302828903aa061c00681890026061400b86c105d20b9c03c832b0b461c0c0978ad50dee0cd441c84770ee21e7a35cc2890d72013439e8187030a0a2438381d503120ba4173832b0dee1e7c006804d0c0a0a240ea82e9065606240098187030a1c1c00b8ad5066a0b9c37b86af04de20e40be87c10e811dc618e828904de1dc435e882a8e0b20e407d87048eeb0a240c281870d8207541744715826604dc658471189a20e32144c715051201341978185031208a40c38710809b013441a472397822f6c39147158e2a05ec3bf476581ce36da3a2cde705cd1c563a2833b0f06202438a831f0efe1e043c2873d0eee))))) (q (q (q (ReplayFast.packedGroup 6 0x16242d0432d865a029479b857501ef0cb40ff80a50e4903c607b80f10bc3030c062801a888f06ec7cf82bc844b0d0c0a4832d03fe02941128f48838f13147ea80c1037101fe302814906620d0c13b8317040a2e6426281c9038e1c0c14587510ce6158435d4065898a18141a181490a121cac06680d100fe071c091826100ca0b7c7bf84468baf029425642898512170c2de80c5038e13dc130400d801a033425645b78dae006a2c9c56512e115362a683b68973034c03281888347062425c822f045a080c7e281a30099115622a84528a9b153418b40b58a5a02d228bc3230e390b5e23782d6895b0cbc31742db86860b6a01dc50f00750a5619c833b11c508c6201832b03720a2c248860f0ac20b8c39a85b283730cac145861081eb05241a385e109ae16dc30382770dee03d407785931f8a14cc09185708283320c2eb85dd1b560d340a5832f095a145c3ce84b90c1e050425e854b03722c0414a82308a2f12b41a684030d0217fc28b8774895b0d34050809b019a12b23abc2030ee91d5619585c50c1d1a06340822c8ea319cc284474d835a00d40188508833b0674141c02f03ed06ce1418b96824304842f081b284cb099405d4749805e0dba364c04d09721b2220fcf65083e08aa393c72715cd00663028fd5098a00623a3c56b0b45006600c84b884cb31dc13245959abe35ec0ed8d7084cb39d40ed8eaa828316540a082648d5b2d0c35683ac8207040c116473f89ae16da39dc3f300791ce664381f88e6f0804045445597621152397c22f0e4a15d2395c11b0fdd1ca63c58e391cee076c75845998b421fcc2cc472795162bea392c22f0a2608a2390c4030e6a01342c38b448e3b09d4073828e8e2f135c813471389821c0a371c5270ee11b860ff86e28db300bc6d446d7829a2e1a364c203045d1b1e30381ff0ec11ade2ae81b90fb1021e2a480868d23048c08d801a8d030d342ac85650ee9196e2488d628ae309dc16f455f8ae2157c0264633802a0fd4486410180120404284462f8ad23cda315c3c70955188e27f80d68b93004400381008b73174c203458b89ee167a294c1c90b9113a60738b1a89cf16e4148421b8d020c6c19c81fd0436310225cc56f0aba0132168c2d10b622eaa250c6091eed124e27f8c8280030004274447f800218aa228c0010c450cf619e8f24885f0d6423f84a084ff263c58342259e6e08a44a2827f044908de33186650c4e1a7c11b442d865e1c12204c2d50b45101e5958f8c880b14bc30281410b2609dc5d643ff8e461cf422943db89ae0fb425e86050c1a3d042e182f905fe1dd48288f5a86a714541b340f9897a04bc30640ad8972196a000c0ad107602b41a9881301f220843e0800086a702b441b84bd06a616d41ed8767069a136c056883700021e743068f5b10661e6c2a885670b161fe410f87b087b702b407c840910410d5e25e86110c1a0bec2b6855b09fe1d0472f852686a702b440383ff06a61f0a1aac0d70b16177c2ec82e30b3d0d4e000831f015a03e44108837081211a4073876709b60d4c32a86910d62056414788330ff20bbc8138bf506a21ec4135879a86a7132c1ab835306aa1b24365842f020a032c21680b30ba624ec1ed43ff815a1abc41b43c187e616ca07cc0f909ae02b430e8b4505f20d2c3d883ff080e0f021ffc0ad106e184426087f90c1e000405688370aa2087c3cd85ff10650f0605683ff1026000407c8de70fa62d1441b85b518a21f0c1e0828a87ff02b407c84d70c3a0c1c17c8b45106e0fb425e90530d320f062c3883281f302b42f087d30bba20dc000835507fe204c257840508a21cd407c87c306562d1c14587230f36183c26083250aa21fe404983c10a521b1a07cc001095e0c8c13a85bb01da18cc07c445784ea1a8a228c0ad080f160c4194405815a0ffc40980ad09ae20dc2f087d30bae17740008f5b10660be417184930c1e1cd42da85c518a21f0a1ffc5d70bba02b441b84bd07fe0b8c306812f0807160c24943ff815a20ca0d9c93307da136c065862f08ad03e6000835701da101a000c0ad07fe00042378812800302b41ff800108d22082000c0ad1076379c05687d308061d9c08583ff08e21f9441d84d70e6e052425f860707da12ac00083590d6e20dc20282e501f2367c0688bc881f302b41ff883b08be0b9407c84511efe1ce207cc35301a21dfa000c0ad08061d9c3e9810b07fe11c43f2883b09ae1cdc0a484bf0c0e0fb4255845f0002139c1a980f701f21f0c17286d705120e042298e570ba6014c02f81b30f42339c73d8d81047a2cb236bc4d7001e0ed47a6900106be1cd206fc0df19051ade05687370a1220da201c0ad0805155e19680a502cd12b626c84f102ed11ae1018201121910162ab8bbb1f6a1f9a1ffc4ad080a02b441b8821107602b441980ad09ae0cc41ab8b0f15c21aa4813846b0f3618e46f388130f620c742da826b07fe1b5c35b8be48d533f5431c8555025e19ae2c38b7a8c5f117423a84588aaf13141f685c701f211d421044ad815a1cda235c0ad102612b43fc4405815a1cdc056866b02f21d9a201c1790e6d100620083a5074e341a200ccf507563b820d8c1b100550b5e07582d687bb0ec402642d78b761012056c401015a0b5c3ed84b50fd20f7422f840308e61f8c20487ca88070d5c3f087eb0ace184c3068fd50656) (q (ReplayFast.packedGroup 6 0x2cc08282de84970cc4262835501ca03ac0b38ab1019a19ca10dc09905190476073811d02750206000808113ca26b450c86e7067209ac25086b30cae087449581791176050c073848d04362d74541808d1562159c1ac85a514ca2e6c23884170539020620180810eba05fc64185d905c6168a10ec5df153d083e4a38275129907f62328d6c827f0bf4391412181ce11a456e85d50996047612a84850c9903b62dd80ed179e3cfc80c40919f1a101c7ce86630be60242084c6ff09c629ca04ac469154d0246349851680032b1c00089a9012a29fc0488a3d0212249c0638179019622dc08281170a1e285208bc143066e0c7413a80e71906174c79287890d3a1a7c24386570d261a946248152821f0cdc18e835109fe1aca084ca9b099e0d2c3d48ab909ae087430e85b91429024604a8a7f000226a418e84c10122249c0638179050e032c45b8ab9020a047408b846901323e8455682670519024604a8a7f000204245bc871b01d20242084c09514fe22dc19880a701ca1c6c5bc4091955a023e14783570ab615b42de85270e8100060008a3d135227843dd8339063a152c4938179116e1284359865709fe1bfc3d24001958e163c49389e10f7626a404a8a7f02f2143c45b84a10d66195c37f8aad02422ae423486b50c5a194435886850286136c15881fd06720c744178a1501ce086c3388a9b041e04fc048808f020a043c08482730196092c228847f0166174c33b8fdd0492231c2be857f0002180a2c7c9a913c2152e57284a089ff050c27f43c1913a050c1e0450f86562e4227fc0e704ea083a1e0c89d13fa28ac073875b04ea0f02225c2e50f6e283a1e0c20f0d650a3e3bd835701f2170c2c7874084cf099c641428d879e0d8c1d9801a8437195c7998153090e086a10ec21d0ab615b437187350b7e0f0210ec4c11d6a1dec38985c50b1e1dc2107c6930cae055c0a9828d051e121c10c820f0439099e2ad856d09fd09162b68712841b050c18e80e7041908ae2318fa0838f1ac42448c8882ef123c0bb40c1857e1f0204acac7018228f419b89a9063a02544938179116e138c24686550f761a6c4f08c83018e174c06581051e4a28543578b4b1559062e172874d03f5030656380951bce26a44938ab9063a05e423488b70962138c32b86b30942278406380cb020a09547d087a4812b2b1c1dc80c1012a26a451e8a151536133c7c686630cc2195c35887a909c6128455c88b713c22cf42c681c681832b1c04a833b0772379c4d48a9b142a2ae418e832b0d5e04342348aad08f63e84590824515a222dc2e986f7038e152c7bc4095958e05a42258267050a0ee4302822b06961ef445b87a902920cc47ea8639012a2ae4060850f0b7a2cf40c58a308bcb1c8c30e422b850a26a44f085e504551f0651c8aed152508ae0a287bd187a08aa3dbc9db147226840948ad917161012133c33b04ce12c474282d196f22b1a133cac70f6e0d0c1dc82850c0a379c45b8ab9029213141988fd50c72025423480c10a1e16f428d8a310f22149c0728f7902ce0b440668266888f0d0c223474d866213147fa874c8f6f2b1c4f087b70f7709ac4d447b786761d6c3588661057e2de22cdc5870b351ec65208c5115610c0e181830b861609ec5b847a18aa6266a3afc0d7174e1c0a386c70d14311d5619886391eae1c0e20180d7204e123c07d466b909a22244558553116118c620180f9025e15843d082e28bbf179472642318cd608c211dc4030ebe04b42ef8754845727844d48a15080a28f2106c4b101263ccc32c86950c6209d4146820d0919068619781ff04563cdc1a5860715fa068411d858f0b1a2b4c24b8702812b3f5404a86388f5b09b41a843ff87fe2dea3d4c553093a1e9655686af14291e8e2308aac8f4313fc694446187d211843cc479f9f6a1054306479b86561c12210c4b308411e5e2b285a289fb0f8427e85a28f2713fc1f0478b8b7e0b8a3b1c76307091dfe69b85a285bf1a041a181bb205e0af42c2830b05fa03ec16f4773865618442e285bf09ee16823b7cbed08091a0e049868309c5101619c827512de12821a6c34d1b56320c0a58b4715a60504202462189fe18823b5c27705591d9e2588e60837b07fc0de825917fa06220ccc32f0ade0662317c2e90c5e0b9a0afc009000e057a3b1c5310bda098406283868c47001c06440819faa158457084c508060cc40a48607068e1d7c3118080836309b45e981b08c6b043412a412b990604ac2f5425584aa051a242c4850c691d86088810d11e51d7e20181b90ebb13ac3ae424b868e188412582de8eab176427f82e30ea91d762c387408eb70c6c1a845e59e3a128618e83390bc90956073825485a715a42d1412b9b56160c1e48c83069a052c30385a90b6217fc18b8209127a04aa080c5870b4102063a0858705a61a6417184a101020404104424f8af6093a3a8c11111f5188e20186230ac23d02095c12b019502ae004800701561d4219ec1110679142e303834b15fa07fc193850b1e0e030c3bb81891ece2b52101c20309fd09fe297827e8dcf0c7418d897a8ce70cc415e8681040e1a62144c0f10dce0a22152c0a505c2065479682a5040219cc03781c103e51cae18582fd05510b6e2e982da8e3b0ef464e4629864209d407586288d7701dc0694289851218e2340c589173918be1a18fbe8c1f) (ReplayFast.packedGroup 6 0x13ac27682448147028c0a241a58c7e105c1554199a0d62d0a0c5c3951dc105de54680e9114905c6307840882d738342158ed482cf07fc1938f66828b00bc0694115822a38620a1c6fb08a9050639c85a08277129c52c412b8ace168a090c5810ed9044e135886a8213158c2d14103828a042c11b816b047a08e480740fb86761af207bc3c9159103d616a8f7506c20f72077c2fb0225037e67f8d5d072e33c206cc03706d501fe0048622801b01d4038801a800300045fa800c80cb03647de401998e61c546ce8135194d003600082d3001a000400c834d158d0066000800d003207fc0bf80a5098a18e479687a6803300640bf4035860a1d5a00cc07f00320b9c00084c50bf200d44938ac70002006431c800d1faa1314151855d168e01943a98df3060a1dd409440ab863e19ea04ac52f009901fe000800d003205fc0ca80a50a1202ac7ea863901de1d4c2ae82a105163f1403781c503e5019600085690032042c51e403593c209b44b14019803205fc0068001158e15a40528509054a040c31c4019803205fa018c497093e17943ee4019801a08ec000832f014a142407280f5124e1c6c55c400d8002019400c85d702fe12b42618031001a07fc197814b11a6031c1a486e10b0a09740d981bd03323eea00ccac7003201941a5800103fe0cbc302817f018e136c06f401980ca2b1c00080a50a1207fc3a9803501ee06ac0a4832f0a3e0d2c00c406580ca042450a406580ca0004172807f15c217fc2fc85b5097a02543d888ba80ff0194172800100fe03ec56389270f3a12f404ac00101fe2fe40bf814108f602546e140fb9a6a01fe03f8001014a142407284c5065e03ec0908ac71faa18e42ae8411083204bc2de871b1572135c1ff41218ade170c3ec40fb9faa00040328179014a14242e48f4d0d6e039426282e5065e2b1c31c8f5701f6409430c8b4509922b6455c838d167e1e04702406580ca0426169800080cb0194000807f158e2de450a8927116e1e7425e87a280ff05e44934065867601945638b7914fe285424088b680cb0004052850901ca1c6c1684001800201941958b0f00fe000403289ad047608c406086af130226843d088d6818308ec084407f80ca1abc18e807f000203040bc810916462ac452088bb02ce09ac4f280c706922d2c082811116e62af2084c32b1b5608c42c3812a81830194357831d000205e41a2823b11762a0c55884e31696195c08286b30942279406381770ee501fe032800100fe04844e7831d0d5e0304426892b122e08c456c8b4a8183030452088bb0e3e2ac2060c2310cd603048108108824301fc09084c500ca00043b988e113ca26fc11886af13b6154c4eb412180ca000435786390b8a16fc090872115b2273c25086b10cc21b2c06088f7121e245c48f84cb0baa10c203fc17f0286019400086391faa17142df82e302760004032823b18de0c7449589e512ce01fc27b826f04c20d442a780b30da1059e541848d1175050e00080650476048209dc4c506560b840e181f503f2147406881668243087449540f98ace100c2cd80f8822f12f430685c30b7a162a076cf5705f2020658281850c3901960328001010203b408b8869130225e40bf89ad03a2264c4d0811f8222048208bc0ed12f2020443480651302115c4cd40ed8102019400080ed10fe27b408b8a0b02fe05a443f89ed066e0c7450c870d034a26dc2a8856704d6087c1e04117863a2d2c37f810b0cae1acc38684a1136d03b60c5808100ca000417280ed037e045c063820d021e039c0a1834907920cdc25e817116e6041408c811f041e04ec2b3821a841f09d417a84870d2e1e242f7851682e309d42f48bbf157a30a456e81710c9d08361e488ba822f09d4106810f04d6279408b81d11795083619b887509421ac434d8b8d116222ec0e8c40319060f6c2b08734837f22240df83c9148106fe4c889bf04d612345158567034a2902076c0ff17f22db45b780ed066e09d420281bf079236dc45d85ad156106fe43a845713ad03b65fc8321111228d42dd846f179e1a8c076867b0cb2083c03386950d8a0a420d2c403190636ac29780f8831702040bf417186421a4c3448626827722ec1068a828103020409d8001159e26b209dc08100ca00040bc898112f2235c0a2849d135a112c3548f5d133611bc33c408180ca1d34000813b02f202045678a1905ca2b3c2a08966810304ec03282e50e9a02040b881450a82099c125876f1299020609d8065128e26dc4758991063a1eb404086b08277019419880010316069450c800100ca0b940bc818b027618e47ea85c30b7a15540df804c834b0b94381875f019e1a0209dc755156224ac52080eb08de042c31482f70275062e000806505ca18e40c5865303a21682040c6611c9a280a032c00101020d544d6800101020d5450c806505d20a24000808106aa259c1378541117606943b24289800202041aa80650e9a0ba44b3854114310a1e201875d0c61099e137826b1281092e4db8541128105c6464854111d501960328081037600041aa8a19117605c406387790d020af4143858505fa2af42308699156105c60bf8065810200041aa817918de24ac33683551432092c38d8abd0a9e0cc42628343037618e47ea85b50aaa05c43318693189a09cc032828915623d5c23780fb164a2cea0b8c17102de))) (q (q (ReplayFast.packedGroup 6 0x62c0008ac9000228fc0858337006a08d428590270e2e035c07889ab09922aec2e98a9d04de3e342348c610cbe2f1c333866509160fac17986510d3e1b7409e802b086607f4010837502e61c2c05b807c806b000451f89e304861ac4250810313560c7c45c80a50fce164c5578553157600d454e8f2d12ca09b40a44103800228fc4f182430d621284085833702060bcc10e82f112ca26ac3338665032a1a1c34f82750ba6175415a8abb153a2d1405c824e84eb1934000802b035e41bc53184710e61090e00082f4820700044f18a3f04ea042c19b810304861ac45f242758002278c51f810b066e12247c686650cc2194434f86b105720aec25081af161a17dc4d581950e61062e0008a3f066e0ecc50b827506360b9424e8ac915761c5c4f181c70206122420385f51831037e06f83a30316115467944ad821a044447a4405880a1d8451444a98b762aca253c2a11461123e3dc87ab03ba1ed2176c4b700010bae0058078849b0a345cf42499d2e3a443778d7684070d0c74740f18676409c38b80d7091e2aec2e980fb16420bac18f831d155e2f1c45c89ab01e228fa0a4c33b13c602e472685df0cce19844d586870d621d6c5f58a1705da0c6418f824d049222e4564857b161a05240528f790dee164c101449f893e04dc0998c96893f347409a8c94873318141cc403786d600dc78f411385be039c08942cd944622545298337053906d60fb81fb059a06d224bc2e70d81121e2b6878483b3121c0ec8df1026236d2243cded026236c2242c0ff05d237121ffc33907fd11fe14a88a483c3078474081d91ca107860f381e11c4d11ae2a483ce88ab0e8c1c98d068747037c0c5839d072233d20c5c3a1073e062a1ccc6071595037e06f8d5d07460e6476b4295852a0c7c1a886b10d66198432b8b5d123227647268a8c88a30c9c3b5444b855a09dc1734431882e019220cc3470c41104621284271c3d10163b0810b120d0ffe19d88c487b705a455443b58a2a1852188cd311f16215a133c2670099026e188846a8117080404d808b076a1cba1e0c08f11650cc653f83db08be10141ff8a7508e629e41e089090662146a1ffc40514fe2d7432a8661082229e478c83fe8823101418f8a8714fe05ec6f389090e3e28b2202c89f02fa29fa1edc3db150d0ffe0bd890887b729fc1ed8a7509663fa21edc3c112120f6c53f8de702fa28b444f83dd863e1c7a1edca79011e05a41e089090e360cc61988a84878305ec53f42e3863e13a20b4c08f076605a455a8151048b03a438d4169811e054419d816908460c7c38d80e908d2043478c80fb01ce199416f8ab30ca21a7c3cd813d068e0d2c0338a3713b217540d8826b0056257417181af137905461d9815102f624644278355064224bc230834705be1e6c496415182a2023e1d983c1011e1ef4122817d109d091624e855305be05f445e86af1159023e1e0817d109e1c6c23488bf068e22f43cd808f02270b7c07588ac811f12cc1a384d30c0e043419d87af0e0a10b430e885506320bf412285d301f60d3c089826f07ce023c42c84ab010e0af21e0c17b02f222da1d9c00115890d5e25b8b3686ab0c7c5a5434d800226aa1a2c46306890d26122884702f621a2122c35510ca21a41a4847310c60d3443341c7821609140e38faa86ab0cec437835510ce21b4237886b1bce217c118885d10c6133c33c434d867621a40868f190cca1b74437835510ca11e443081fd0ba617541a6435590d22c842a985d3069b0f8442f434990da21a421e886e868b03ac28d433181ce1abc16f43259c06371c0988cec8643043408888f8861700045628303990636ac2c1873505f714442d1419f864e0c5c56a819f01420bec59a42f78b023cc217ac66105e3393454e41ab8686178c0d542e391b226742a989a285bf285416f817b11d90b7e1718881067605a450a82df08be0bc450884cd021a0afc33186650cae194436e8b5d141a11e44fa8a1b027a0bd44f7812905ca17546ff839508650bd650a83e10ba607f450242f1942a0b8c440831f0f2a28345a5810b1436379c4f742df94360b8c44082f1141a2d7432a86611e3228446f389ef05be3e32178ca150966286c7f48a1485c705f450a42df899e2812168c2d103ca079c57342d195f6078c5ff42b183fe309c79b42a58012001c0b380c88547177458b426389ee1e4413142a18c12182c026429d863e33145ae428f8696190a146cbd504260854696428b80022b22144c95f0b762522133c12f1a51089607580e7115d03c62ab80f10449092e0298126848b0c6c5da4237819e00120c7c26f1c8a063c1788236848316f417141df9bc2377c0ef8dea81db03b43ac42398baa22320d0c6070696059c57e81a10bc215442b78303003a3c9a0fec4cb03f903de07b8ac4846f0c94341421f897a1e7a10ec3390f59086e2578b4c82cf02840b3403185fe00c2107c1d50d5908360a68632840b1bc405d41f583ea233c10a8d3283eb39941208eb283e707940f18cfe83a309bc4a141c584c607243c841c39bee3aa42138e9c837f384c77d84271dbd044e0898876827712a409d41bd8aa2007401e41b3881600f20d2c41503490316303834b15fa0c9c05480c50a561b1a062c32703fe02a40618167045e1c94062801a835707242b840c3840a030c1d9809d01150316062830a828b) (ReplayFast.packedGroup 6 0x89444140ad896202b40aa41599b520ed41b540839faa020a016c02d0555054e2888fa482970dcc02d414988d219c209fc0e701d225da092c5cd00b20a246e4411999ce37f40988dbe82230dc40888d2f04263522088c211042a394a087c73b05a903de0a380e70e1103c613c822c80d701ac02d40df875a037a051c0c30146006a06fc0df00b503b601e8da881af05ec00080f68137018430f40839e8603fa02fc0e718c1016e04d81190222020c02d89cd14ae0ce40be829d00bd016e041814901360444092843d02fa11f402f8de7063e016c1a886b30cae0b342018231027e07b4271815301e20234587856701d9020e088814901ae049404d879502f605f402f831f06a21ac4330808314b60afc47f4083822205f402f86af02323c5c07c828700b604fc08780831369035e08884b70f92035a0a4c09b022205240bd817d1e521e5448080fb14b9052652a811102fa017c14e81258672052204dc12514ce046404d89ca82930464088833b02f6237204dc11114d6134c303826b04da262c4aa84fd00b6050c2d087470b46161c52485510aca13ec527801d02921cd430b85af14ba05ec4808553093a29544fb84b3064e026c4c74149822205f402f84d31906187448083051c9a198c32b81590ece023479680e713ed050e2ac85830b3d049608c8111024a3c5c0a1805b0292263413589cc829310f41438de708f9050e088817b023204fc18e826b11ba05f402f871f138a1abc3ca89b5093a271a09fc1111e2e05ec468817d00be0c7c38f89850d5e1e544ba849d130d049608c8111139229a4135843d131205ec0be845f030e2fd447f805f00b60cc408584b106aa095452986af13e90466088817d00be04645bf8125149a133c08c834b02222dfc09f89f50f36299a09fc11906960444269861d0ba62dfc09280e7080e1c6c02d8de714b5046653581110286292c25b80d7024a0cec08c831d0f2a295c0be805f0dfe1c7c1aa8e450caa016c08289570cc206ec52884cf0f0e02cc1308447027e0af20a1ca69025629aa092c1250efa0442092c11102f604445bf88fe823304644c68a6b02223c5c534411982222dfc4c48111069610b45bf8a66822300045314103820617bc2fd8dd6820737542fa8ddc81e327c45e78a4681af297c06b805f14ca1df438d824514d6039c52b86af13f1035e0be8a64818f124480340c5893e348a060c10d0216252a05bc17b000102c63618000814b356c6fe8e010dde37fa041c9750e9627c202fc899112e224c44a8b7f1e2e21c41a4826b00be016c0418891046221ec0e3817b1091020e02f805b1126225c44a8f1706922dfc43884a10d621a6c33085d50dd60cf442480c110f5017e4498897112a3c5c1a48b7f10e209ac6f3823b050e22440f680ff08fa11a46dc405b944a28840bd88f1144e288c78b8b7f12fa26e42ef8a1e8057035c01582a10a22182c18982cb00be3d4402d808311a6168c2c8408381ae00ac150851506020c3c165805f205607ac7a682ad05c900ae16580a500560eb406380b70892113402f80d7205607ac7a8805b010603147f38f4d024a00540be82e50162034c643825704a22b54195829b1e3e03c401e864881e3167456540b1879602c432e894f078e106c78f40c582f6020e16580a500560eb406380b70892113406b805b01060f2c01e82cb00be40ac35d8c870189031e0a58fe70df9020e05b80a500560eb422680d70596017c7a8805b010605e47a78125018e034c0b086d717660f1c06240c7990e095c128831702c61b5c10685470189020e05280d70596017c7a8808301a6031c0bf4083800202dc052802b075a112422680d70596017c7a8803302fe3cbc08c80c709e206241d9903d0106161425584c706be15e42d140c58b3a2b1a015c0a5018a00aa065c36b1f5a0da2015cf5500b6299401580b709b2016c27084b714d500ae165805f00b602dc0d781050196174c2278a65144e00ac350866901e20cfc0b784cf14a103c627084b71201035e052805b016e0b2c02f8bb70a7214dc29980df01961364229849109c2168453040cb824a038422984d114c9029616581ef05cd016e05b82cb00be135c02d82a3092a029202dc4d700be016c0a180e1024903167aa80de814b02dc05280c50596017c05b84d706963f9c7a681250196321c7ad40cb8c0e0d2c57e801509ae032c0bf8329190a034c10381610419032e26b80d302fa1c3c05840c585960b9205bc2cb00420b2c83840a582f60c2a045c4a905bd0226303850b02ce0d2c06281a115fa17847a4858d065a22f404481a10a162a82044c1a1018a142c54280a50342133c1a581ff02ce181c57e85e1018a0c9c285808b0112080c7a482b1011a1d9c32a86611f1a290a052c1670c0e0d2c57e85e103fe09740d080c5064e142c045808900be032c49640898eee067a010c001004101f604483168043008449483b300fa05e445c8ac9063e28fc55d811102960cdc26d8dab19060f2402d85830b0e2a742e989e30362259405b833d142e035c4d580a5032a1b2c13a40d7863e28fc19b8abb0222181c1158aaf04d6128424686b51502194425d89830bd62b7435c85c101ca10ba05bc31f066e04440d889650d421a7c36f86b5094226ac052811f142d02960ca906f03fa298a03ec02112520ecc1818ac8806b301428b40218766)) (q (ReplayFast.packedGroup 6 0x2b3c4f141fd831a3ac20e0c2fb1b3104f609e8020835b07f40e040398a3200e420a829f1fde1d1c0d642b38bde17d470e42b18a221d220e5c3e908c6072a149c3f507f906c66728eab03623ac20efcecf031a3b0a0bcc215193104f6145817902fd04b637481de824f00040108293024e04f40bf8abb155e24a419d871b164203942e9812d0aad0a4e09e800115762abc0938929069a0a4c19d802104d609bc4f18965068a2c8416d8a16852708a41a6413d9bce0082093c17902fe008203ec07d024d04de09e813683f30bfc17e82f903ee0a4c0fc428f896a4012036c02303c601b210cc21919350a2602d824681b3215c147868a801f036416484eb0512003c1c442ab88960ba2154c47f052a0d2442785df10ed0526656818d1951047608684cd08d2017c0738149023a0bbc32785ef18710a8e8108b5884371b5410d85b502dd0a6e26890430ff60ff203ec07d09550a262768361076d0886110861c84ff0c7c18e8348827f04fc1a441bf99fa1c7468441ab835603220bfc3b302fe36ac17d81be84fb123c3228bc484f316a4616427585f240ea0dfc583092506d629281b4824b03fc092416b837e05ac21484251c0d095e17d8ebc84a3094412b8d8b0316361a12bc187033e360a128cd891b0a06346c642018f1605ba0f5c7930b0621520e9c5890541071e3ca80c709a200f469b41b980920f540fe81b881b7031c1fe404f92a2010613c80bb1c7601046af86ef074a38d2020c041009e38d2020ce3b04ea01045a881d501b638cc0e98ebf1c7e32fc13c80bb008606d61e9818584a20702027c27500822d4413c81eb08ee41aa020c2570082388c13a8cbf1c6602ec13c8e3b003e0e9471a852100860adc0368e3f0c6e036c12d8c871f3606d416581c7175e390a020c275197e02ec13c8e3b0a4601040668d2b003e01b431d8ff3074a1a9c3798e3503da080415b83bd0a0a013c71f8e3d1c82390c2a2818484eb0eac13c41eb9c6609e41d583a51c6a38ec13e847503d609fc14481f704b6321c0da82e11c8617c413a8e408513036c5a8800112c909fe05d86ef1abd07ae13c83ab197e0e9471a80431c76148421181c70d7e1a9c05d8e3f07a607aa13ece3b08f610542fd8e4084f309e471d8cbf031202ea13cce3b0176063471a8ffd0c7a39042f88e4284eb00042e64257819a34aa0fecfb103f9094635f86a703d5056e0ad8bbc849f001c1b642439a1e3c040cb8ee8847735f41548e890b6508c623b82c48103246448e808111aa245c78b891a83030b840dd81808103245c0be8b7f1096237c19c826b1236100c24689050eb22c7c58785671eae23a417c82e3011a0202117c41501bd08a618e80fa844f3f247f44225830a108204ac5a9012906162978184844309fc7ad421d805e032a106caa516fe27520fac20503ea062c088420b864e08ba103cea11d02075c728406d871e01b2100c38f0a7d07f61c783de83db0e3c1f241eb871e0f8a0e3c38f06f507061c7837883730e3c1bb405b88e2016a034c06900b506c61cf805a8347119402d41a18736016a0cfc39700b5065e1ca805a831b0e4c02d418b8722016a0c4c3a100b5061e1ce805a827314f402d412f827204ba0c0c07703f105ce17681b882df0d5c0004031860e00c20b3c2a10d71024603f801101f900d6073833f021600d42418090806b00d412a85f30f11058e7a085cf0c19056610585a5049904f60c18427084a37ea09cc4111c2a10ac78841379bea060c2148ea6825f382c77084291dd5049e2a684aa81c7270c17240c58892113401e40638a72018c388401b80e601bc00d40a180a60baa030cf570711005e0308017065e0bb47fe861080c3005c5fa832f05da01847a0856f0e91018600082ed09c213445fa801702f6019c0be8f170d5e0f0419882df0962039c5d186590ca2058c09c40298cca1944234813c80330bb415980008023005400880c8802f0004197801717ea006428a8415169203140b7836e802f005c01480d3018a0cbc00082ed087a3c5c7a08795044e07ec06f906b168625aa014c017065e00a405080c500c206047f781fa818b0bb419780a916050286014800105da05ec19782a517ea0dbc7f78b030ade08b2014c6af00520334030c32f000205ec0e78173045100a6000817b065e0184050802880c303341978181002e0004197815906be00642de86c901be07e45db906a802f0bb419780170c2100a60cb8f6900fd0066176832f0c21005e1768001065e145400b841517ea2d241b78b0302dd005e28a85b505da0cbc00b80a901422c0c014836b081a171c2de82e905ca037c07181eb018a06240308381003103167fc827d058e0312071c32f03ee411403180e30345031606f81f700c2088483b876880330234000817d1e2e033417482e51ff206240e084b920e6063416f83c10646039c2734017800205ec19786050a56034c0c382290ae608bc20f8013032a3fbc0f580290aba0e3c172812f0f2a037c161853100ba30040648015024e005c00c8137026617dc65e4019800205f478b816302cd005e00c800102f603140b18ca31b36005c6d141878002034c0bd817383fe0804064805d01bd05be0bd8009000e3d1c069416786620f0416f84b104a9058e0008f1702c6042c0868a3b030e2b020b1c0011e2e24841908187125d05860b4896082ab) (ReplayFast.packedGroup 6 0x399c05e801f0a0213ac0c98389050a172201bc0011d9a386c08784170262374a007c02718e2000c1df82eb001e032c004800707122bbc2758367083600da030cd0d004f04bc000811505c61c6408a82e30b02332c283844319761104022843505d62bfc00183cb19423d540138cdd0fee012c33b8f6303260a142f88d13202e018208ac10f082a0454689412f83120004097810f082e37440988ecd1c2104be22085f50089003e0078624822b34c45ca410f870e0e14275824e81b30ba42428dc1031a36fa06ac1491955028e06982a5000e02bc0048f5508b22c441578ecd0506168421a81ab07320b9c01e8caf049a24da04bc09706d902861d5802f1f4a025e790809680b700040358ffd00b602840c685fb1e110286035805b1ffa17ec778406b80b605fc67d81891dbd016e775805b1a22065c781405b80d631f463d805b1e2200bc36c82b9036501ae0358eea812f168c06c802480d7016c7888f031ffa0b0c067860d0b4636541ea8aa080cb06840c68caa804b14540cf4001800201947f8806b1eca009436c82cb01a207d411685a3058a0b244d8406b87720004032802f019e0344179849905922c142888f21021e07c40c3806b0142025c824852f0b42098412389e8814301ac000802f021e061c17982c901a2033c03281a302d603541818ac2812f00040678065000a3fc412880d10e5204bc0508097042205d40fe8e9e8143141c2868f0e80d7000401780cf00ca03441798b051e42144424c810f03e200140c382c900d6028417486af158600040328ff10346060c20e896c80d7000401780cf00ca03441798b051e42144424c810f03e200140c382c91fe2094403583030146068c552828f02960d5c73f8e9f013e3b82051c2f300d600040688303036101ae000806f005e043c0c380d105e62c1479080651fe2033c128817b037e04a408a806b01460c3c0b541bf800200bc087818701a20bcc5828f210a2212640f882c9019e05f40bd82e1037e0c3c1b8806504fe0b7c1e0892f023a2b020dfc001005e043c0c380d105e62c147908511059201947f881bf0a76156c13341bf8b422b2a0d8c2c900ca2b0a087c00100ca3fc402d810e830f01543e3416b800201947f8818704a205ac130828913a105ae1eb83d900b63b52097c3571a950456094826905c903ce0798224821f077c763406b800201947f881a3025e05ac19086ef1c1101a6174857105cd019600082eb00d20a7c000802f02fa043c1b6806509d601aa087c3ed1d1101ae82f834480d30bcc10e405d83ee258469e89dc80030004069803300d201741b684eb01be062c1c24069869a037a02ec29f0002034c7da817b01be3d541a683851f1613943b18da501520d84279859d00ba2a5449089a30bbe277202ec00102f6068c12389e911c60b2420c8115138101461bc89148003016c00080de80530434014400180ba0e1c0288ce308b2342c02e80cd193a05ec034806b0772043c0008d091eaa032410a8e551a0e08d4281823304e1043e17580cd00a2338c034806b15ee2bd40bd803d07da1604790807f046a0e3a035caf715ea0cc40e381be80d3116402880cd069a0bac6718d0b15ee2bd42ce810f007a14e41f68cd90b0208fc1c7405181be01a4035839103120c6c58880cd00ba11640578f55069a06c47868d4f1d0e317c02880c51e150c6e1c8818900d6033406f845916220c6c2c08f5503623c346a78e871cc6084433a431b8e660c6a1c8c06b00d2033406f84591d52352c77b8f551d06014477a8c4b019a017405781c7162108f615f8b050589027e11e809e871f3274663809f1a0d07460e8897286f71abc5654379953222a408e8a0886d70bec1b54377957e146c496421f853e0e1a0b2c29f043e005c0b2421f877e037a0b2c399053e0b2c15c821f162208bc20586110c1a0bfc288816486eb0bb43eb421f843e034a041c2ed01050dce1f8847c82cb05942bb437184ea3da21afcb510f061ba466743579a8a06346a7434d804a0a7c1df402586ce2b8c1b484eb004a037a147c1a302963b52050c17b0141067e0588aca829f0afc0a78f3483170bac17941878316061c77b819f1db5061e0c3818d1dc5062e7868ee703163bfa000c28f00010a6e14d800081b30364000434b9e8a0002112c2250001071e0e38000843b087400040db81b600020f5c1eb000108c61188000844f089c000434587fa0002106c20d0001018e0318000867f1084000433d9e36000219bc79300010cbe27e8000818f031c00040cb8196000201bc03700010c461888000865b215c00043298e86000218ec78d00010c6e2368000862f1f5400043138c8600020dbc1b700010c3e58e8000861717440004303970a000217ac43d00010bce387800085e30f8400042ef9f920002175c4d100010b8e239800085b711e400042cd88ee0002165c4b300010b262698000858f135400042c589c20002161c4df00010afe25a80008577000442a85450f250ae626e8000856f034410bc0010a6612d410b846b00990a4e000869105250ad61cc81b2853f1e5400041ad87a614940d641b383663c82145c45b000105fe0c681a11a0905ee0bd800082fb05f4000413d819e2d0a000c0010765049e02a870080431b045ef8b42800304f4000828b024e24a4010817f097e379c54e8abb0e3603942ab89ab0bbe)))) (q (q (ReplayFast.packedGroup 6 0x5ec1648051021207ac094810100720ca4134811d0037002c01c82c90c0e034400d80f50182053a08ec061020712b437240b782fa02dc5528039114e0834536831f0672202c4cb8143020609b44ac832f0f2e0404519804d023a0a7c0bd8125951e1c7c489411d80a2117c0bd847d152e244c5c0811d0baa2f1c0728a0704e606541938d6e8207083419c831f053a0d4454786b1053e19840bd8a9718d6244a05bc0b700720144081847d06521abc143811b85ca0704011410380720bb414f87d6816f0b4c0be8a6f1152266427180b70caa196448a86610daa3c6454c829f15222d9c16b85b502de2822071c4b101ed01460be80010072014400c8aa480a301440008039020622a45378a99141212c423480e30c6a0c5c16389148207014408186af069605bc28882b10b7e1b4c06f4103800200e455240e391522a442308a0880a30bcc1638001057e035401c8aa5163e2c3c18c805081830fcc1f7847c817b0fd41b9409188fa0002042c01f08f90166176811b1e8100fe4a782db1f6900e61648317007205f407f817b0b462b3c0a482cd007e0bc409482e5010a0734010812505a601640608d9e807f16842c387f30b46154400e82c902fa00e45678617007e0afc2b1856b0ace0b540b383330b6204ea01fc14902f6168c1648317159e0eac288894f02be0dba01cc17b0b460b2418b80bd00ee168401f80850072038c6438150807302f403b803f0071021603b85a305920c5c0a08150807f0b240f582e1033500e62d18101040205241668acf0072269454b89230bbe277a01cc5a3017a0b2418b8151059205f40a480bd0b46040410082cd025216843f98551003a01dc22f8317159e181c6438085012201fc0a081f903ee14447b5836f00720f0c01f816702960cd408183e702b20434159834e82b30204074885082a3253c35d40d9859207ac59481911fa217ac19640bd85f6168c2a8801d059205f40a48317159e181c0f582e70b42160c2c3804d04f602f418982f901b216ac7fe814b01a60b0c315414b8aa2007403f803d06dd02f62d085830b0e013413d85a304020b240f582e702920b342a8801d0c0e185c04a85af02960c9c05e414b859208845ab81a882930b2416281b70b460c5c567817b05623dac4a7815e81830ffc060808111860a74422413f82f601fa09cc4ef07ee0a0419b8dac825f24c42678aa48233078408c41238486048c0d0818d1a05048e67c81891db9046e17c83128233097c661411596a21ba408a8cc3031a332208ac19703c102260f98ce103ce3aaa030c0610111042e1908a3b02162482087c10f158502260448cb480c3018470581891c0d043e086892c81b30a9c11d40d585d60b3416240cb8b4616843f982fb0a660a8405ec03d0af1008e01180bd1d82062476240bd8342065c76440899972063465b406581aa01946e681971b9d019606a80650312372a041c00b010605ec7f38129088a025a041c00b1d9a3f2c23e82eb08721114091811b02f6022406980af02fa10c4178808302fa002c04b836500fe02f42d185a103a600f205ec399159600f400b834b05d2056409f80d881130264805408386ea1dfc565406d8c0a25b2030c1970342383a01fc2c90441008e6748ce7031a33aa005c061001600fc1b18417082a008c15c82db0b461d1c2a1863f03660c041554061801600fc17486af05ce0d841b1802305720b6c0308551003a0ad2030cf750762012e19b8aca8047002c15c82e305b602a40118415082e18fc01f804505560e6417f8be0808b3e2c2d0402385b6034400585a7057208bc20b803f05560bfc1808be080170b6c01181c100460ae416d82cb082a102c20b8f650016095c17d82e905ce0aac06986af08a20bfc18084ab010e167c2a3857880470b8c011896900160ba40be817b07820cc418f8acb125a0cec72289af157e022407d826d13cd008e35782e9001705f416d8f65082e1054171845f1bca002c1e0833105be12c40738ecb01ee06246e2400b85b6105c0bd82e306d6001c005802f16ee008c022403f882a0b8c0be82b9007e0f04030804b0bf6308a025c2db007e0ae41cc83630816105415a83cb0162012c0e781591e6226ba025c417082a012a030c363082e102c20a82db1b8a306c60b82b50796039c16f804b834a1cac1054045882e0b8c16d817b06d6002c0178119031a065c675403f86c6105416d82b90b461d642a8801d0366181c60d813912d9008e1c585a0803f007c16682db08be168c0bd817d05be044c1e083db095e0c8c12a81470cf600fc32c86570d2a1acc0138beb0b760a440f18022804f0544490402380460b64337806c803f0b6c00f817d01fd007e16d801f0b9a168c0be8113004d00de1898aca804f022c6ec401f803e005c17682cd05b6117c0be80831e8202c42d182fd0b6a009c17285a5006e044c6dd403782fa044c0be8daf05be0f6c1e0872d134608441358d2513ba033415e4027803e02c416d808302f6005c1d582cd064a002c81481fa803f005c17683ab05b60ba40be8083034e371c37c8058801f3c147768f150dde365a001c003001e33dc680818d1a19003e0078189032e3b92007cefd03423b62001c00f004e31c40308f551d16000c0ee8eb880073d54745800300023b346988e1b008a012c33b8f63006e0bac21a82e302620f2c2c08dd31aa6) (q (ReplayFast.packedGroup 6 0x240ea800b002200e41668013057e0ae40b885a10e8e168c2cc853300aa376c31f82530ace0f0c27a827d013a12aa008c02502f6004400a804c8023012c004804303aa0b9c1ad82cd0016009415f82b9002a00441e68163021e24b417888550a4e04340ae805c8023009400a82b900960414004804303aa0ba4173835b059a0afc0698011021e0bc442a8527057630c41e74011804a010413b835b059a0754005801306560cf4309903704a6121c01e855b07f200440e4852916a204641be80950dd206d40ec8ccc802b002402181d505ce0d6c00a404b80120b3404140158c7e02a400b801509e6012a041c17d03aa002c22f807187b61a341e0404d811202ea004c1d500260094038800b0b02040c020804d0106028c005808505d23974175845d094a0b046f38acb028a0cac5fa861306da041c243855b001214a4104408585ce008a038c1d50016160401280130b4201342998408809b04543764043804a004c1ac8055009a3a6c66f8e9100863a4a026c04d19ce07a47624055804a07540818b4306b618fc0548216809b01340478169152901360268cef03d23b42026c3d319d207a4764404380860ee40d6402582f601340ea8025015e015403885a102121d1c09382dd08d20eac3944071804a01540ea80af01a20d6401c8ac3163e0c0c2b3808480ab075401280af00260d6c1ac804d00e20264052817d00aa04a412580e1014e049c04b809a814f0afc0538607059212ac1d88418814f0a5445f405583aa004c026802500aa02bc1ac80a5014e026c0e183b903da1b347cd846901733ac474f80cf0f7e35e204dc3b903aa026c31f8017157d029e0d78b2f026e05f44598aa9152a24844ee84af01d239341a080b90cc6199c32b86871626055a052c04d004a075405780a504da2772052c359012f05f41ed81cb078101e67578ebb1d4a1bbc6bf405583aa00941d580ae804b01340ea818b00160b3402a81531f4a160405080250d162cbc39f849680ab075400581530b4501360b880c301ae075400980cf00aa0eac1ad800d009a098403c8097014a0fd414d40a58252042c0524097819e075402a804d06b60b9c03cc2610686071202ac17d019e00bc0ea800100f2002c80b901300aa160413a82ab0d810136061800d06b60eac0178013057e149c0628097019201340ea80c3001a0d0c0538013005e0eac1ad8527018a0adc1dc872904ca033c11b81e503ae081c6ba8e8d084a06e2064c35b03aa01c42938b9305ce1b0431f8017159503161fa82930bce0a2a04bc35b056e0754061800d01ae025c0948343014e0eac00983b90e5211a404d40a7808e073c57e863e8137033c04d4097819e0eac0098097026e0d6c29381d50772029c12c809b0c7e005c56140a78756004c09b81d506b60ee415b825d03fe18fc04dc04f04ca16540dc820703b639ca04bc35b0a4e0afc026c52f009a3d641d88b4080af0afc06a4013812e0d6c04d8013014e01341d88359074a0d6c150835d01e2075415f83cf0aa20f4402b8c9116a2034c0be86e9087e0bac06286d7025a03f409981351949029e04b83a503aa015c0098539192214d42fb835e813b0fe417380e101ba03bc155409b81360f342d1409b812e004c05480d103aa026c166906b16a21c1c08182e705d209dc005817b019a34f40e8826104ea0d0c298861f094e2e640b9815b014d026e04b8013015203440ea82bf00660d6c1e2817b013a03248358b51019a34f40e882610a62026c30f8791025a080c08540f180c60bca064c2eb176e0e0415085b68027075431f80a903aa18fc04b835b002a0dfc1c18012802b0afc026855f1f2d004e0ea809701e20d741d28057071a1e3c11e81d50c7e004c6b281cf052e0d6402382230ad6032400a83f901d6053a064c1d502f6034c31780c8814f0b3422f80a702120f041ed80e906ed03c604b81d5023a18fc07883a7041d03c604b81d5015203c41ad855f0e7a14e409e8260823b025c1d482cd033101a67668d3103aa002c7aa82bf0d820b9c034817b023a05f41838309068e10ec1d88fd70b422b2c5fa82a903aa09b40e8411d868601a2057c0010147002c23e409783aa015c7aa82bf000209f45a1800b1a6202bc2c0849b078a025c0bd80a305d102be0ea8057001611f42c087070875015e02b811c8133053404c80ae80830b44393804103d21eca08ec3a72081040e0818cc1009e07a47244103820633ac0f28cde8207078c5f1408f81be0b34011403582fa0cec081811d02fa0244047889b006a29ec51482870661023e19d805f093a221407f8287011d0476198817d00720cec081c8a100be29f207fc331151203fc16480390002168c0bd811d02060bec0f5411d95120cc401c829f0efd040e18884050db2018207fc0390002168c04180ff02f604a47f3829f06d103fe16481eb05e2144c20740eb85922b2a05bcf2101620d2c13c4051816e01440958aa480a302dc0758b1f00a200e4081847d1bce05f40bd88a7063e049451940eb80a200e4081847d1bce02dc090817d159e05ec07f82e501d6221c517897f137603a408e40eb81d621f450083dd11cd03ae07588a3006a0202075c45701d621cc1a4811d84d636da081c0b70e8e0b2405b8051021207ac08e82e5053e05ec094812b0c0e265c0818b891be6102c2d283cb007a0a3208ec29f016e) (ReplayFast.packedGroup 6 0xf2c2338123061a0bfc32080b1055a022a006c2f701a600344ca80b311b226741a484cf16ba40843c3403780020b8c2c080050182172c05e843700c23ef403580650262010c0898017069617d401f8c9f19ca3324108899d01d20d22017c001000a05ec004802d0b420bec2d18551007e06f400e80d3018206cc27b807e801300b425186070c0a0c5430480470d1e0024565806d000a032c0fb402d8572000200dc001005a102c0de82e3082a006c58880050162034c1e583071a6200da016c01b000211f42c08441086a06f4050806912b625ac02c896880370004016847d086a006a016c00105c60112015cab705461e1a006c04d022100160028ffd00461684006802b0dea00bc01185a3001a00140a986d9025600b2017c023001a00146b5803d00a60104621402b801a00140158d6b005e05ec81c804a805f00140068d6b004600f40298041182100ae01185a3000a00ac00581528057008c2d1800d0056159c36c402b8056008c2d1800502a600b601185a30aa20074006829f008200b43038b8f004300840868ac2805701bc01185a1001a19f2011c02303aa05f4002800b00ce010c002802303aa002c0068005005e00ea011c02300de01240bd802a8093008c039800500ce05f40218005001a00ea021c45f117a02ac559403b816e0282015c00d000a0a7c10f800280470014005817d08be019c4ae885912d2005c13f867a804305ec498400d8756001600083a7019e00340028d8b0c023622002c00d000a3b24779800100ee17dc2fe82e71e063c0416784131c1e04cc6e74005801a00040678077004218047638ea90bea17ec1738efb1df240341678f811d06036c04f80048043003406886011a95003606780d1001a00846a28d4f0dde3462010c0d1019e003401086011a350086068800d004218046a34021800201dc03a80d1019e0034010817d02f601241ea80510dde350402a8185053e036c2968177008600ac68f402180020ee402b82f305922c140f686cd1f36008401d8d171a7e1bbc69c40219a8a353c3df8d18801b000406780d100ea01dc033800d0772015c17982c9160a07b436786cd1ec6165c01080230076016c028874707aa18fc2008ae90009016e0008aa307aa2bac2008f590c8e14cc73f403b86b200ec2348961158609bc00b89a2807738a42348ac280470004067800d05e60b240688b0506b2015c0bd807500ce00ec00a8e29158611a4011403b80020d6403b8067154600ec00488cb12c22574231802280773cec575803b07a618046c9403b8c02361a010c001001a0ee406782f3059207b43668f9b017218040f686cd20b23a846bd8049035a01ec1ea80bf00f201447f6400d80ba0004067817d02f601d403b800d05ea005c31f800500420cc433f803b04fe01f201dc0931361008600b82f502fa05ec2d085a3002a38a435782e9049208444d38939021a00840f28e0100760c2a006c05d0002033c068817d02f601d403b80c701fe0eec02d803905f616842d187f3002a2b0c4b682ef0e923f44162849b0e6e0034460833b063e3a1407d8a1d04da03cc6be84f713d5016e07f80d102fa05ec000807700b6020416580eb058902067f782b10459016e668867f00b601f64598859069209bc07d405d800203440be807501aa0a7c17682ef1fde0ac407f82fb045a22f402dc093135d01560288055114a24441988f19096235ca02ac0511529014e6b58053053200b401ec4450079010e325829f1f2500f614f80a0805b0004017809102f6102c15c8043000500a620a835280472ce40b64003873211f420a840b0572008c001801d001e3bf42fd8f04801f0b2c2558511007a151c36c80288007008c15c847d05960e64205801d0956003c0018511037a151c014c1650ae9003e011801d057205f405181d5073211f420b8415081600bc06780d101da003c1e085fb1b22354c6e98eb91dca01ec07383d505be02d40168e8a804711f420a8551016224b40118abf1e32019c014402388fa10542a880b102462afc08680230bde018481c806a805b07bc016404f8662038c16f404d800608140cb804d04260862026c179009d01060488001001601bc14c8415081601cc15c8041009a168c07685fb18b1013602080910002002c0378299081601cc15c8c4f008703b42d14041819e0634048800108160ae402883d516aa070400dc1bd0b45004e00a80130072024408080410086034400d80f509f2105c09c4043802600e4048804101f20b2400a810903d6010c094831100c1010e3a889228083004c01c801500823e2c021811b002601042d1854505f60cda021c0390b46154400e810105860244357804305f60362025c5ef00b5010e01c82c90c0e0c9c27d827b018235f430b807c8083168c01c810101220b2419688551eb62eb42f582f9060a1a6420f8b28802724c4492831f002a004c16d808116b2118432c821b11dd004e16988db002a117c04886af025623bc48580e7101612c4472801301ed005600080391262000401c817d002a214a012c09301ce006602883af0b461544056401580a20064169803911b62494234801501020d64357890b11de12c4405818f023e03dc47288cd11fa019c08b860f0376158456686aa802b00e400c81cb1249004e03387631ee20192008c8b50452214a004c009004a004c06f4009804a))) (q (q (ReplayFast.packedGroup 5 0x3ec07f866301ca031c2588657067e398404680048023000c00080391585001600485c10596000416d82c5000a000c01c801112da09b44f5860f09f6355a008c009137a018c11740098012003c19d8001000600e40be817b118222bc00b823108de0d2445a851b002209bc1358b2102aa216c43c81810471002600080030072003c0038009002e004c78c82450cc6267c6b48a768027000c00080090462005c01c800714fa2aac4d380e901260062004c31f000a00040018039001e05ec55b8b5d048a0d5438f8655158604145228661059a035432d8bb700a204bc2ed8e4d005627ac059834305f6098a001c00302fa00041e082cd00120bd445e400980060022006c00f000e29c401a86af13f5000e007833b063e001c0bd83310962005400182df01ce1f1474281471582196430382c90d2a004c554800d06aa11bc2dd879905da005c018810b009e0a441f389a310aa0c740f184ab04d6021c17e8161057a277200ac31f001e000414f80d505da00546f38ab30e3e290a00ac00101aa0bb45654003863e003c0018ac1021a08ac1bd8ab4800705f40bd82c90026003417a832b08be0c740014013862e0002007c00f003605ec0008015059a004a007c00f02f624b2007c17b001e000400e8027059a0bd4497401d803605ec00082310025006e0be817b109e05f40bd80010072214a007c00105b6003c17a817b002a24ba007c17b00020b6c00a892c801705f44604007801e00040be80070ace00e400588c0801f002c0be800100ae0f02005c00f0036001c2b3800b0002015c0bd802707b62d7432a86611e322b0200dc0070ace002c2b6817d02f6000416482f508be0b3415d8002801f003c15f800101aa0c7c561802104560d6455b400f857e000406a82c900720bcc16d800c80170d6400040078b46001c00082cd05b6007c1a5800b001b0c7c0bd802707b62d6432a86611e322afa005c0010b46001c166817d0781001e003800106b60d742d18227001305f445f400780020d642d182bf058a0b2455a800101aa0b1416481cb16ba2b0c32c860d0daa1b6a001c10b00e100060058003001200040148399000e067a005c00500123d94000877f04ae0dac2d0800b01a60a0c12d813e800700240018acf000a095c1b5817b02bd000e0048f650002000c00580a3001a2b8c3a28102800f002401680010aa234dc00e840b001d000e0048f650002001c171802303ee17b40bd8002800f0004004847d06ce402c1b48ae309de13ac0698007033a379c643861b1ea1003600080090052002c69b80b112d100260168009003600040bd817d000a00bc00182e30b0200dc0de800d0066) (ReplayFast.packedGroup 2 0xcec0008039000e3c6402f866313fe35a44bd400580120b2c00080030072003c00380050022002c07f80d509c61d3c5614005800a0024165800f067600040018039000e002c07f8a1d01aa120456140118002000c01c89b2800b002414f8003000200e40be88c1000e000400482db001e0c7c0088f190e36)) (q (ReplayFast.packedGroup 1 0xd2445a85df0e3621e407281170c1e090419f40078006001400080090d5e08c400b83fb0072001c00689a7004a284a003c003000a00243578017001e) (ReplayFast.packedGroup 0 0x6000400482db000a01440638231002e00e4007817d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24890 : (runProg 6 (evenMask 217) (s24890,get4 s24890 0) p24890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h32 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u28 := (R u60 (R u32 (R u12 Z1432 12) 32) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u56 := (R u64 (R u60 (R u32 Z3282 32) 60) 64)
  have u48 := (R u64 (R u60 (R u32 Z3283 32) 60) 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24890 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4623 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R Z5625 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2158 u34 34),(R Z6474 u88 88),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7347 u28 28) u116 116),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5123 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R (R Z5809 u48 48) u62 62),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6680,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3528,(R Z7599 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z509 u76 76),(R Z5275 u62 62),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z6014,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R Z6858 u104 104),Z2522,Z2522⟩,⟨Z3830,(R (R Z7805 u104 104) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5449 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z6238,Z1800,Z1800⟩,⟨(R Z2810 u56 56),(R Z7119 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4675 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5667 u48 48),Z1127,Z1127⟩,⟨Z2185,(R Z6520 u28 28),Z2185,Z2185⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z285 72),(R Z5164 u63 63),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1349,(R (R (R Z5833 u56 56) u62 62) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z6726,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3578,(R (R Z7654 u88 88) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z557,(R Z5299 u56 56),Z557,Z557⟩,⟨(R u29 Z1505 29),(R Z6060 u28 28),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R Z6905 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4139⟩,⟨⟨Z927,(R Z5494 u48 48),Z927,Z927⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z7181,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4730 u62 62) u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,(R (R Z5701 u48 48) u63 63),Z1158,Z1158⟩,⟨Z2223,Z6590,Z2223,Z2223⟩,⟨Z3366,(R Z7509 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z5192 u62 62) u63 63),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1388,(R (R Z5859 u56 56) u63 63),Z1388,Z1388⟩,⟨(R u109 Z2363 109),(R Z6795 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3649,(R (R Z7697 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z618,(R Z5335 u48 48),Z618,Z618⟩,⟨(R u29 Z1567 29),Z6116,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R (R Z6986 u28 28) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4186 u63 63)⟩,⟨⟨Z970,(R Z5528 u56 56),Z970,Z970⟩,⟨(R Z1949 u34 34),Z6394,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2982,(R (R Z7240 u28 28) u104 104),Z2982,Z2982⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5092,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R (R Z5779 u48 48) u56 56),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u60 Z2245 60),Z6634,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3460,(R Z7544 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z447 65),(R Z5230 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1441,Z5978,Z1441,Z1441⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6821 u88 88) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3724,(R Z7776 u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u80 Z712 80),(R Z5404 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u98 Z1755 98),Z6164,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2771,(R Z7084 u28 28),Z2771,Z2771⟩,Z4230⟩,⟨⟨Z999,(R (R Z5577 u48 48) u56 56),Z999,Z999⟩,⟨(R (R Z2053 u8 8) u56 56),Z6436,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3044,(R Z7308 u88 88),Z3044,Z3044⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4633 u56 56) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R (R Z5631 u63 63) u103 103),Z1091,Z1091⟩,⟨(R Z2162 u34 34),(R Z6482 u88 88),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7363,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5133 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R (R Z5816 u62 62) u63 63),Z1316,Z1316⟩,⟨(R u45 Z2304 45),Z6684,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3542,Z7614,Z3542,Z3542⟩⟩,⟨⟨(R u12 Z516 12),(R Z5281 u56 56),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),Z6022,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),Z6864,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3866,(R Z7815 u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5469 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6250 u28 28),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2820,(R Z7145 u104 104),Z2820,Z2820⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4687 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z5674,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2199,(R Z6527 u28 28),Z2199,Z2199⟩,⟨Z3325,(R Z7493 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5171 u63 63) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1356,(R Z5839 u56 56),Z1356,Z1356⟩,⟨(R u109 Z2326 109),Z6755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3594,(R (R Z7660 u88 88) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5305 u48 48) u62 62),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1532 93),Z6074,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2589 49),Z6946,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4155⟩,⟨⟨Z932,(R (R Z5499 u48 48) u56 56),Z932,Z932⟩,⟨Z1853,(R Z6356 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2921 113),Z7206,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5063,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,(R Z5759 u62 62),Z1169,Z1169⟩,⟨Z2230,(R Z6602 u104 104),Z2230,Z2230⟩,⟨Z3384,(R (R Z7516 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z352 u103 103),(R Z5203 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1393,(R (R (R Z5868 u48 48) u62 62) u63 63),Z1393,Z1393⟩,⟨Z2382,(R Z6800 u116 116),Z2382,Z2382⟩,⟨Z3680,(R (R (R Z7706 u28 28) u104 104) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5350 u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z6134,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2719 113),Z7004,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4195⟩,⟨⟨Z980,(R Z5547 u56 56),Z980,Z980⟩,⟨(R u98 Z1967 98),(R Z6408 u28 28),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2993 u124 124),(R Z7245 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4466 u63 63)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5097 u48 48),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1202,(R (R Z5785 u56 56) u63 63),Z1202,Z1202⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6644,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3465,(R Z7553 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u12 Z472 12),Z5240,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5986 u28 28),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2505 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3767,(R Z7784 u116 116),Z3767,Z3767⟩⟩,⟨⟨Z724,(R (R Z5413 u56 56) u62 62),Z724,Z724⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6187 u88 88),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2775,(R Z7089 u116 116),Z2775,Z2775⟩,(R Z4238 u56 56)⟩,⟨⟨Z1008,(R (R Z5583 u56 56) u63 63),Z1008,Z1008⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3048 u124 124),Z7313,(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4575 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4654 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z5639 u56 56),Z1107,Z1107⟩,⟨Z2172,(R Z6500 u28 28),Z2172,Z2172⟩,⟨(R Z3207 u128 128),(R Z7372 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z264,Z5151,Z264,Z264⟩,⟨(R Z1333 u28 28),(R (R Z5822 u63 63) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2314 109),Z6702,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3563,(R (R Z7634 u28 28) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5288 u56 56) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z6036,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6872 u116 116),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z4122,(R Z7821 u116 116),Z4122,Z4122⟩⟩,⟨⟨Z906,(R Z5477 u56 56),Z906,Z906⟩,⟨Z1823,(R Z6262 u104 104),Z1823,Z1823⟩,⟨(R Z2834 u103 103),(R Z7158 u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4694 u48 48) u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5681 u103 103),Z1146,Z1146⟩,⟨Z2212,Z6574,Z2212,Z2212⟩,⟨Z3337,Z7499,Z3337,Z3337⟩⟩,⟨⟨Z298,(R Z5178 u48 48),Z298,Z298⟩,⟨Z1360,(R (R Z5846 u48 48) u63 63),Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R Z6767 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3614,(R (R Z7667 u88 88) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5312 u62 62) u63 63),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1536 93),Z6086,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2613 113),(R Z6951 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4166⟩,⟨⟨Z941,(R (R Z5505 u56 56) u63 63),Z941,Z941⟩,⟨(R u109 Z1905 109),(R Z6370 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),Z7211,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5071 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z5767 u63 63) u103 103),Z1186,Z1186⟩,⟨Z2235,(R Z6610 u104 104),Z2235,Z2235⟩,⟨Z3434,(R Z7533 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5212,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1401,Z5927,Z1401,Z1401⟩,⟨(R u109 Z2409 109),(R Z6806 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3691,(R (R Z7719 u28 28) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z671,Z5376,Z671,Z671⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),Z6142,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩,⟨Z2734,Z7017,Z2734,Z2734⟩,Z4203⟩,⟨⟨Z986,(R Z5560 u103 103),Z986,Z986⟩,⟨Z1978,(R Z6420 u104 104),Z1978,Z1978⟩,⟨(R Z2998 u124 124),(R Z7267 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5105,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5796,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6656 u116 116),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3491,(R (R Z7567 u28 28) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z492,Z5248,Z492,Z492⟩,⟨(R u29 Z1474 29),(R Z5998 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),(R Z6848 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3795,Z7794,Z3795,Z3795⟩⟩,⟨⟨(R Z748 u16 16),(R Z5423 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,⟨Z2779,(R Z7095 u88 88),Z2779,Z2779⟩,(R Z4250 u63 63)⟩,⟨⟨Z1029,Z5608,Z1029,Z1029⟩,⟨(R u109 Z2116 109),(R Z6458 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3054 60),Z7328,(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4666 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5646 u48 48) u63 63),Z1114,Z1114⟩,⟨Z2178,(R (R Z6511 u28 28) u116 116),Z2178,Z2178⟩,⟨(R Z3258 u128 128),Z7381,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5156 u63 63),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1345,(R (R Z5827 u63 63) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2318 109),Z6717,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3570,(R (R Z7638 u28 28) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z551,(R Z5294 u56 56),Z551,Z551⟩,⟨Z1500,Z6052,Z1500,Z1500⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6894,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z4131,Z7844,Z4131,Z4131⟩⟩,⟨⟨Z922,(R (R Z5487 u63 63) u103 103),Z922,Z922⟩,⟨Z1827,Z6278,Z1827,Z1827⟩,⟨(R Z2839 u103 103),Z7165,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4706 u48 48) u63 63),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1151,(R Z5693 u48 48),Z1151,Z1151⟩,⟨Z2219,Z6582,Z2219,Z2219⟩,⟨Z3352,(R Z7505 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z320,(R (R Z5185 u48 48) u62 62),Z320,Z320⟩,⟨(R Z1381 u28 28),(R (R Z5853 u48 48) u56 56),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2359 109),(R Z6773 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3620,(R (R Z7673 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5326 u63 63),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z6094,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4174 u56 56)⟩,⟨⟨Z962,Z5522,Z962,Z962⟩,⟨Z1924,(R Z6380 u116 116),Z1924,Z1924⟩,⟨(R u60 Z2961 60),(R Z7231 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5084 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R Z5774 u48 48),Z1192,Z1192⟩,⟨Z2239,(R Z6620 u104 104),Z2239,Z2239⟩,⟨Z3454,(R Z7539 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z434 65),(R Z5218 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u109 Z2421 109),Z6811,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3716,(R Z7771 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5395 u62 62) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1749 98),Z6154,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2764,Z7054,Z2764,Z2764⟩,Z4218⟩,⟨⟨Z992,(R Z5568 u56 56),Z992,Z992⟩,⟨Z1996,(R Z6428 u116 116),Z1996,Z1996⟩,⟨Z3038,Z7284,Z3038,Z3038⟩,(R Z4510 u63 63)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5114 u63 63),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1286 93),(R Z5803 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2279,(R Z6664 u116 116),Z2279,Z2279⟩,⟨Z3501,(R (R Z7572 u88 88) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z504,(R Z5254 u56 56),Z504,Z504⟩,⟨(R u93 Z1484 93),(R Z6006 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6853,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3811,(R Z7800 u104 104),Z3811,Z3811⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5438 u48 48),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1788,Z6214,Z1788,Z1788⟩,⟨Z2785,(R Z7111 u88 88),Z2785,Z2785⟩,Z4278⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5616 u63 63),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2133 u97 97),(R Z6466 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u60 Z3060 60),(R Z7336 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4603 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4626 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R (R Z5627 u48 48) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2159,(R Z6476 u88 88),Z2159,Z2159⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7348 u28 28),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5126 u63 63),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z5810 u48 48) u63 63),Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z6681,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3531,(R Z7605 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z511 u76 76),(R Z5276 u63 63),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),Z6016,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R Z6860 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3854,(R (R Z7806 u104 104) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5464,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1801,Z6242,Z1801,Z1801⟩,⟨Z2815,(R Z7137 u104 104),Z2815,Z2815⟩,(R Z4306 u62 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4678 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5668 u56 56),Z1128,Z1128⟩,⟨Z2189,(R Z6522 u28 28),Z2189,Z2189⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u72 Z286 72),(R Z5165 u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1353,(R (R (R Z5834 u56 56) u63 63) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z6748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3589,(R Z7655 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z558,(R Z5301 u62 62),Z558,Z558⟩,⟨(R u29 Z1506 29),Z6066,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),Z6910,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4142⟩,⟨⟨Z928,(R Z5495 u56 56),Z928,Z928⟩,⟨Z1838,Z6350,Z1838,Z1838⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),Z7184,(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4731 u62 62) u63 63),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R (R Z5703 u56 56) u62 62),Z1160,Z1160⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨Z3373,(R Z7510 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z329 72),Z5193,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1390,(R (R Z5862 u62 62) u63 63),Z1390,Z1390⟩,⟨(R u109 Z2364 109),Z6797,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3651,(R Z7698 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5336 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z6118,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2705,(R Z6987 u28 28),Z2705,Z2705⟩,(R Z4187 u63 63)⟩,⟨⟨Z971,(R Z5543 u103 103),Z971,Z971⟩,⟨(R u98 Z1956 98),(R Z6402 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2989,(R Z7241 u28 28),Z2989,Z2989⟩,(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5094 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R (R Z5781 u48 48) u62 62),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u12 Z2246 12),Z6636,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3462,(R Z7546 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z455,(R Z5231 u56 56),Z455,Z455⟩,⟨(R (R Z1461 u96 96) u124 124),Z5980,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6822 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3741,Z7778,Z3741,Z3741⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z5408 u48 48) u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u98 Z1756 98),Z6178,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2772,Z7086,Z2772,Z2772⟩,Z4231⟩,⟨⟨Z1001,(R (R Z5579 u48 48) u62 62),Z1001,Z1001⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z6438,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨Z3045,(R Z7309 u28 28),Z3045,Z3045⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4643 u62 62) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5633 u48 48),Z1095,Z1095⟩,⟨(R u98 Z2164 98),(R Z6484 u88 88),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7364 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z244,(R Z5134 u56 56),Z244,Z244⟩,⟨Z1327,(R Z5817 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3545,(R Z7618 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z518 12),(R Z5284 u63 63),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z6024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z6865,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3868,(R Z7818 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5471 u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1815 u97 97),(R Z6251 u28 28),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2822,(R (R Z7146 u104 104) u116 116),Z2822,Z2822⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4690 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5675 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2209,(R Z6528 u28 28),Z2209,Z2209⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩,⟨⟨Z290,(R Z5173 u48 48),Z290,Z290⟩,⟨Z1357,(R Z5842 u63 63),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R Z6756 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3595,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5306 u48 48) u63 63),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6078 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),(R Z6947 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4159 u103 103)⟩,⟨⟨Z933,(R (R Z5501 u48 48) u62 62),Z933,Z933⟩,⟨(R u98 Z1859 98),(R Z6358 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2927 113),(R Z7207 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4398⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5066,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1170,(R Z5760 u63 63),Z1170,Z1170⟩,⟨Z2232,(R Z6604 u104 104),Z2232,Z2232⟩,⟨Z3385,(R Z7517 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u72 Z380 72),(R Z5204 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,(R (R (R Z5871 u56 56) u62 62) u63 63),Z1394,Z1394⟩,⟨(R u45 Z2393 45),Z6801,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3684,(R (R Z7709 u28 28) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5357,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),Z6136,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2720 113),(R Z7009 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4198⟩,⟨⟨Z983,(R Z5549 u62 62),Z983,Z983⟩,⟨(R u98 Z1968 98),Z6414,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2994 u124 124),(R Z7257 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4467 u63 63)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5098 u56 56),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u32 Z1203 32),(R (R Z5788 u62 62) u63 63),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u60 Z2256 60),Z6646,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3467,(R Z7554 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u12 Z475 12),(R Z5242 u48 48),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1469 29),(R Z5988 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),(R (R Z6833 u28 28) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3774,(R Z7785 u116 116),Z3774,Z3774⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5414 u56 56) u63 63),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6188 u88 88),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2776,Z7091,Z2776,Z2776⟩,(R Z4239 u56 56)⟩,⟨⟨Z1017,(R (R Z5586 u62 62) u63 63),Z1017,Z1017⟩,⟨(R u45 Z2096 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3049 u124 124),(R Z7314 u116 116),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4583 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4655 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5642 u63 63),Z1108,Z1108⟩,⟨Z2175,(R (R Z6504 u28 28) u104 104),Z2175,Z2175⟩,⟨(R Z3208 u128 128),(R Z7375 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z267,(R Z5152 u48 48),Z267,Z267⟩,⟨Z1335,(R (R Z5823 u48 48) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z6704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3564,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z528,(R (R Z5290 u62 62) u103 103),Z528,Z528⟩,⟨(R u93 Z1497 93),Z6038,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),Z6875,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z4123,Z7825,Z4123,Z4123⟩⟩,⟨⟨Z907,(R (R Z5483 u48 48) u103 103),Z907,Z907⟩,⟨Z1824,(R Z6270 u116 116),Z1824,Z1824⟩,⟨(R Z2836 u103 103),(R Z7159 u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4343⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4695 u48 48) u56 56),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1147 u88 88),(R (R Z5685 u62 62) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2214,Z6576,Z2214,Z2214⟩,⟨Z3339,(R (R Z7501 u28 28) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z300,(R Z5179 u56 56),Z300,Z300⟩,⟨Z1374,(R (R Z5848 u56 56) u62 62),Z1374,Z1374⟩,⟨(R u109 Z2356 109),(R Z6768 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3615,(R Z7668 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z569 12),Z5313,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1552 u96 96),Z6088,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2614 113),Z6952,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4167⟩,⟨⟨Z957,(R (R Z5508 u62 62) u63 63),Z957,Z957⟩,⟨(R u109 Z1906 109),(R Z6372 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,Z7212,Z2942,Z2942⟩,(R Z4414 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5072 u63 63),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5770 u56 56),Z1187,Z1187⟩,⟨Z2236,(R Z6612 u104 104),Z2236,Z2236⟩,⟨Z3437,Z7534,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5213,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1402,Z5935,Z1402,Z1402⟩,⟨(R u109 Z2411 109),(R Z6807 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3708,(R Z7725 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z692 u16 16),(R Z5378 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2757 u56 56),(R Z7022 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4206⟩,⟨⟨Z988,(R (R Z5562 u56 56) u103 103),Z988,Z988⟩,⟨Z1983,Z6422,Z1983,Z1983⟩,⟨Z2999,(R Z7278 u116 116),Z2999,Z2999⟩,(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5107 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1254,(R Z5797 u48 48),Z1254,Z1254⟩,⟨Z2269,(R Z6658 u116 116),Z2269,Z2269⟩,⟨Z3495,(R Z7569 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z495,Z5249,Z495,Z495⟩,⟨(R u29 Z1477 29),(R Z6000 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3799,(R (R Z7797 u104 104) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u80 Z755 80),(R Z5427 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1770,(R Z6202 u104 104),Z1770,Z1770⟩,⟨Z2780,Z7100,Z2780,Z2780⟩,(R Z4251 u63 63)⟩,⟨⟨(R Z1036 u88 88),Z5610,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6460 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),(R (R Z7332 u28 28) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩,Z4598⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4667 u62 62),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1116,(R (R Z5649 u56 56) u63 63),Z1116,Z1116⟩,⟨(R u98 Z2179 98),(R (R Z6512 u28 28) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3259 u128 128),(R Z7383 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u72 Z276 72),Z5159,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1346,(R (R (R Z5828 u48 48) u56 56) u103 103),Z1346,Z1346⟩,⟨(R u109 Z2319 109),(R Z6719 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3572,(R (R Z7639 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z554,(R Z5296 u62 62),Z554,Z554⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z6054 u88 88),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2575,(R Z6895 u116 116),Z2575,Z2575⟩,⟨Z4134,Z7846,Z4134,Z4134⟩⟩,⟨⟨Z924,(R Z5489 u48 48),Z924,Z924⟩,⟨Z1828,Z6280,Z1828,Z1828⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z7175,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,(R Z4351 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z4707 u48 48) u63 63),Z88,Z88⟩,⟨Z1153,(R Z5694 u56 56),Z1153,Z1153⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨Z3353,(R (R Z7506 u88 88) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5186 u48 48) u63 63),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1383 u28 28),(R (R Z5855 u48 48) u62 62),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2360 109),Z6774,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3642,(R (R Z7674 u88 88) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5330,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z6096,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R Z2626 u116 116),(R (R Z6974 u88 88) u104 104),(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R Z4175 u56 56)⟩,⟨⟨Z967,(R Z5524 u103 103),Z967,Z967⟩,⟨Z1939,Z6382,Z1939,Z1939⟩,⟨(R u60 Z2962 60),(R Z7233 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5087 u63 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5775 u56 56),Z1193,Z1193⟩,⟨Z2240,(R Z6624 u104 104),Z2240,Z2240⟩,⟨Z3455,(R (R Z7540 u104 104) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z440 65),(R Z5221 u63 63),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5966,Z1408,Z1408⟩,⟨(R u109 Z2424 109),(R Z6812 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3718,(R Z7772 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5396 u63 63) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u98 Z1750 98),Z6156,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2768,(R Z7057 u28 28),Z2768,Z2768⟩,Z4219⟩,⟨⟨Z993,(R Z5572 u48 48),Z993,Z993⟩,⟨Z2003,Z6430,Z2003,Z2003⟩,⟨Z3041,Z7285,Z3041,Z3041⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5117,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5805 u62 62),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6666 u116 116),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3505,(R Z7579 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z506 u76 76),(R Z5256 u62 62),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),(R Z6008 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),Z6854,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3813,(R Z7801 u104 104),Z3813,Z3813⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5442 u63 63),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1789,Z6216,Z1789,Z1789⟩,⟨Z2787,(R (R Z7112 u88 88) u116 116),Z2787,Z2787⟩,(R Z4282 u103 103)⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5619,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2136,(R Z6468 u88 88),Z2136,Z2136⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7341 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩,(R Z4614 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4627 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R (R Z5628 u56 56) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2160 u34 34),(R Z6478 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z5129,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5812 u56 56) u62 62),Z1307,Z1307⟩,⟨(R u45 Z2298 45),Z6682,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3536,(R (R Z7606 u104 104) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z512,Z5278,Z512,Z512⟩,⟨(R u93 Z1490 93),Z6018,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R Z6861 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3860,(R Z7809 u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6244,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2817,Z7138,Z2817,Z2817⟩,(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4679 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z5670 u62 62),Z1139,Z1139⟩,⟨Z2197,(R Z6524 u28 28),Z2197,Z2197⟩,⟨Z3320,(R Z7490 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z5168 u56 56) u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1354,(R (R (R Z5837 u62 62) u63 63) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z6750,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3591,(R Z7656 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z559 u76 76),(R Z5302 u63 63),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R Z6070 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2587 49),Z6912,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4143⟩,⟨⟨Z930,(R Z5497 u62 62),Z930,Z930⟩,⟨(R u98 Z1846 98),Z6352,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2893,Z7202,Z2893,Z2893⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5057,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1165,(R (R Z5707 u62 62) u63 63),Z1165,Z1165⟩,⟨Z2225,Z6594,Z2225,Z2225⟩,⟨Z3375,(R Z7513 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z332 72),Z5194,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1391,(R (R (R Z5864 u48 48) u56 56) u62 62),Z1391,Z1391⟩,⟨(R u109 Z2365 109),(R Z6798 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3675,(R (R Z7699 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5345,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6120,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2708 113),Z7002,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4190⟩,⟨⟨Z972,Z5544,Z972,Z972⟩,⟨(R u98 Z1957 98),(R Z6404 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2990,(R (R Z7242 u28 28) u116 116),Z2990,Z2990⟩,(R Z4454 u56 56)⟩⟩,⟨⟨⟨Z139,Z5095,Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R Z5782 u48 48) u63 63),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u60 Z2250 60),Z6638,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3463,Z7547,Z3463,Z3463⟩⟩,⟨⟨Z459,(R Z5234 u63 63),Z459,Z459⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5982 u88 88),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2491 49),(R (R Z6823 u88 88) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3756,(R Z7782 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z715,(R (R Z5410 u48 48) u62 62),Z715,Z715⟩,⟨(R u98 Z1757 98),Z6184,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2773,(R Z7087 u104 104),Z2773,Z2773⟩,(R Z4234 u48 48)⟩,⟨⟨Z1002,(R (R Z5580 u48 48) u63 63),Z1002,Z1002⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),Z6440,(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R Z3046 u124 124),Z7311,(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4571 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4650,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R Z5634 u56 56),Z1096,Z1096⟩,⟨(R u98 Z2170 98),(R Z6486 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3205 u128 128),(R Z7370 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z247,(R Z5137 u63 63),Z247,Z247⟩,⟨(R Z1328 u28 28),(R (R Z5819 u56 56) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2312 45),Z6694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3546,(R Z7621 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z519 12),(R Z5286 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z6030,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2531 49),(R Z6869 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3875,(R Z7819 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z883,(R Z5472 u63 63),Z883,Z883⟩,⟨(R (R Z1817 u97 97) u103 103),Z6258,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2828,(R Z7152 u116 116),Z2828,Z2828⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4691 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),(R Z5676 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2210,(R Z6570 u104 104),Z2210,Z2210⟩,⟨Z3333,(R Z7495 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z291,(R Z5174 u56 56),Z291,Z291⟩,⟨Z1358,(R (R Z5843 u48 48) u56 56),Z1358,Z1358⟩,⟨(R u45 Z2334 45),(R Z6758 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3596,(R (R Z7662 u88 88) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5308 u56 56) u62 62),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1534 93),(R Z6080 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2591 49),(R Z6948 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4162⟩,⟨⟨Z934,(R (R Z5502 u48 48) u63 63),Z934,Z934⟩,⟨(R (R Z1869 u104 104) u116 116),Z6366,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2928 113),(R Z7209 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5068 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1172,(R (R Z5764 u56 56) u103 103),Z1172,Z1172⟩,⟨Z2233,(R (R Z6606 u104 104) u116 116),Z2233,Z2233⟩,⟨Z3432,(R Z7531 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5207 u63 63),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1395,Z5875,Z1395,Z1395⟩,⟨(R u45 Z2395 45),Z6802,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3689,(R (R Z7710 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5358 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),(R Z6138 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2726 113),(R Z7011 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4199⟩,⟨⟨Z984,(R Z5550 u63 63),Z984,Z984⟩,⟨(R u98 Z1969 98),Z6416,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2995 u124 124),(R Z7259 u116 116),(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4487⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5100 u62 62),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u32 Z1206 32),(R (R Z5794 u62 62) u103 103),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u12 Z2257 12),Z6648,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3488,(R Z7555 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z478,(R Z5243 u56 56),Z478,Z478⟩,⟨(R u29 Z1470 29),Z5994,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2507 113),(R Z6834 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3793,Z7788,Z3793,Z3793⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5417 u62 62) u63 63),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6189 u28 28),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2777,Z7092,Z2777,Z2777⟩,(R Z4246 u62 62)⟩,⟨⟨Z1018,(R Z5593 u48 48),Z1018,Z1018⟩,⟨(R u109 Z2110 109),(R (R Z6451 u28 28) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3050 u124 124),Z7316,(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4587 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4658 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R (R Z5643 u48 48) u56 56),Z1111,Z1111⟩,⟨(R u98 Z2176 98),(R Z6508 u28 28),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3209,(R Z7377 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z269 u8 8),(R Z5153 u56 56),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1342,(R (R Z5824 u56 56) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z6714,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3566,(R (R Z7636 u28 28) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z531,(R (R Z5291 u63 63) u103 103),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6046,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6876,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z4126,(R Z7834 u116 116),Z4126,Z4126⟩⟩,⟨⟨Z920,(R (R Z5484 u56 56) u103 103),Z920,Z920⟩,⟨Z1825,(R Z6272 u116 116),Z1825,Z1825⟩,⟨(R Z2837 u103 103),(R Z7161 u116 116),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4702 u48 48) u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z5688 u48 48),Z1148,Z1148⟩,⟨Z2217,(R Z6578 u116 116),Z2217,Z2217⟩,⟨Z3341,(R Z7503 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z314,(R Z5182 u63 63),Z314,Z314⟩,⟨Z1375,(R (R Z5849 u56 56) u63 63),Z1375,Z1375⟩,⟨(R u109 Z2357 109),Z6770,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3616,(R Z7669 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z574 12),Z5321,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R u113 Z2615 113),(R Z6953 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4170 u48 48)⟩,⟨⟨Z959,Z5511,Z959,Z959⟩,⟨(R u109 Z1917 109),Z6374,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,Z7223,Z2946,Z2946⟩,(R Z4418 u63 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5075,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R Z5772 u62 62),Z1190,Z1190⟩,⟨Z2237,(R Z6614 u104 104),Z2237,Z2237⟩,⟨Z3451,Z7536,Z3451,Z3451⟩⟩,⟨⟨Z406,Z5215,Z406,Z406⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R u109 Z2412 109),Z6809,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3710,(R Z7769 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z693 u16 16),(R Z5380 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2762,Z7029,Z2762,Z2762⟩,Z4214⟩,⟨⟨Z989,(R (R Z5564 u62 62) u103 103),Z989,Z989⟩,⟨Z1984,Z6424,Z1984,Z1984⟩,⟨(R u60 Z3009 60),(R Z7280 u116 116),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4506 u62 62)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5110 u48 48),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R Z5798 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2270,(R Z6660 u116 116),Z2270,Z2270⟩,⟨Z3498,(R (R Z7570 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z502,(R Z5250 u103 103),Z502,Z502⟩,⟨(R u29 Z1481 29),Z6002,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2512 113),(R Z6850 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3800,(R Z7798 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u80 Z756 80),Z5433,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1782,(R Z6210 u116 116),Z1782,Z1782⟩,⟨Z2781,(R Z7101 u116 116),Z2781,Z2781⟩,Z4254⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5613 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u109 Z2122 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7334 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩,Z4599⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4670 u63 63),Z35,Z35⟩,⟨Z1117,(R (R Z5652 u62 62) u63 63),Z1117,Z1117⟩,⟨(R u98 Z2180 98),(R Z6514 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3260 u128 128),(R Z7385 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R Z5160 u48 48),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1347,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3574,(R (R Z7652 u88 88) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z555,(R Z5297 u63 63),Z555,Z555⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z6056 u88 88),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u49 Z2576 49),Z6901,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4135⟩,⟨⟨Z925,(R Z5490 u56 56),Z925,Z925⟩,⟨Z1835,Z6282,Z1835,Z1835⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z7176 u88 88),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,(R Z4362 u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4714 u56 56) u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R (R Z5698 u48 48) u56 56),Z1154,Z1154⟩,⟨Z2221,Z6586,Z2221,Z2221⟩,⟨Z3357,(R Z7507 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5188 u56 56) u62 62),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1384 u28 28),(R (R Z5856 u48 48) u63 63),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2361 109),Z6777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3644,(R Z7680 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5332 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z6106,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2648 60),(R Z6975 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z4182 u62 62)⟩,⟨⟨Z968,Z5526,Z968,Z968⟩,⟨Z1940,Z6386,Z1940,Z1940⟩,⟨Z2978,(R Z7235 u88 88),Z2978,Z2978⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5089,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z5777 u62 62),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2241,(R Z6630 u116 116),Z2241,Z2241⟩,⟨Z3456,(R Z7542 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z441 65),Z5225,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z5974,Z1409,Z1409⟩,⟨(R u80 Z2468 80),Z6813,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3719,(R Z7773 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u80 Z709 80),(R Z5399 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u98 Z1751 98),Z6158,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2769,Z7082,Z2769,Z2769⟩,(R Z4223 u103 103)⟩,⟨⟨Z995,(R Z5573 u56 56),Z995,Z995⟩,⟨Z2031,Z6432,Z2031,Z2031⟩,⟨Z3042,Z7290,Z3042,Z3042⟩,(R Z4558 u103 103)⟩⟩,⟨⟨⟨Z218,(R Z5119 u103 103),Z218,Z218⟩,⟨(R u93 Z1292 93),(R Z5806 u63 63),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6668 u116 116),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3506,(R (R Z7582 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z507 u76 76),(R Z5257 u63 63),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z6010,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R Z6856 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3818,(R (R Z7803 u104 104) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5444,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1791,Z6220,Z1791,Z1791⟩,⟨Z2803,(R Z7113 u88 88),Z2803,Z2803⟩,Z4290⟩,⟨⟨(R u29 Z1044 29),(R Z5620 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,(R (R Z6470 u88 88) u116 116),Z2152,Z2152⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7344 u28 28),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩,(R Z4615 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4631 u48 48) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z5630 u62 62) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2161 u34 34),(R Z6480 u88 88),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7362 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5130 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R (R Z5813 u56 56) u63 63),Z1315,Z1315⟩,⟨(R u45 Z2300 45),Z6683,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3540,(R Z7612 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u12 Z513 12),Z5279,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),Z6020,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R Z6863 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3861,(R Z7810 u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6246 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2818,(R Z7139 u116 116),Z2818,Z2818⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4686 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z5671 u63 63),Z1140,Z1140⟩,⟨Z2198,(R Z6526 u28 28),Z2198,Z2198⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z5170 u62 62) u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1355,(R Z5838 u48 48),Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R Z6752 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3593,(R Z7658 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5303 u48 48) u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),(R Z6072 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),Z6914,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4151⟩,⟨⟨Z931,(R Z5498 u63 63),Z931,Z931⟩,⟨(R u98 Z1848 98),(R Z6354 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2895 49),(R Z7203 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4394⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5058,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5754,Z1167,Z1167⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨Z3382,(R (R Z7514 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u72 Z334 72),Z5198,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1392,(R (R (R Z5865 u48 48) u56 56) u63 63),Z1392,Z1392⟩,⟨Z2381,Z6799,Z2381,Z2381⟩,⟨Z3679,(R (R Z7705 u28 28) u104 104),Z3679,Z3679⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5347 u48 48),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),(R Z6122 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2713 113),(R Z7003 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4194⟩,⟨⟨Z979,Z5545,Z979,Z979⟩,⟨Z1960,(R Z6406 u28 28),Z1960,Z1960⟩,⟨Z2991,(R Z7243 u28 28),Z2991,Z2991⟩,(R Z4462 u62 62)⟩⟩,⟨⟨⟨Z141,Z5096,Z141,Z141⟩,⟨Z1200,(R (R Z5784 u56 56) u62 62),Z1200,Z1200⟩,⟨(R u12 Z2251 12),Z6640,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3464,(R Z7552 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u12 Z471 12),(R Z5239 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5984 u88 88),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2497 49),(R Z6830 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3763,(R Z7783 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z722,(R (R Z5411 u48 48) u63 63),Z722,Z722⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6186 u88 88),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2774,Z7088,Z2774,Z2774⟩,(R Z4235 u48 48)⟩,⟨⟨Z1005,(R (R Z5582 u56 56) u62 62),Z1005,Z1005⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R Z3047 u124 124),(R Z7312 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4574 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z5638 u48 48),Z1101,Z1101⟩,⟨(R u98 Z2171 98),(R Z6488 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3206 u128 128),(R (R Z7371 u104 104) u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z255,Z5150,Z255,Z255⟩,⟨(R Z1330 u28 28),(R (R Z5821 u62 62) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3547,Z7625,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z5287 u48 48) u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),(R Z6871 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3881,(R Z7820 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z894,(R Z5476 u48 48),Z894,Z894⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨Z2831,Z7154,Z2831,Z2831⟩,Z4334⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4693 u48 48) u56 56),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1145 u88 88),(R Z5680 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2211,(R Z6572 u104 104),Z2211,Z2211⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩,⟨⟨Z293,(R Z5177 u63 63),Z293,Z293⟩,⟨Z1359,(R (R Z5845 u48 48) u62 62),Z1359,Z1359⟩,⟨(R u45 Z2336 45),Z6766,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3613,(R (R Z7663 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z564,(R (R Z5309 u56 56) u63 63),Z564,Z564⟩,⟨(R u93 Z1535 93),Z6082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),Z6950,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4163⟩,⟨⟨Z936,(R (R Z5504 u56 56) u62 62),Z936,Z936⟩,⟨(R u45 Z1873 45),Z6368,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2933 113),Z7210,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5069 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1174,(R (R Z5766 u62 62) u103 103),Z1174,Z1174⟩,⟨Z2234,(R (R Z6608 u104 104) u116 116),Z2234,Z2234⟩,⟨Z3433,Z7532,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5208,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1396,(R Z5907 u88 88),Z1396,Z1396⟩,⟨(R u45 Z2397 45),Z6804,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3690,(R (R Z7712 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5374 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6140 u104 104),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2731,(R Z7016 u116 116),Z2731,Z2731⟩,Z4202⟩,⟨⟨Z985,(R Z5551 u103 103),Z985,Z985⟩,⟨(R Z1974 u104 104),(R Z6418 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2996 u124 124),(R (R Z7266 u104 104) u116 116),(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4491⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5101 u63 63),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u32 Z1212 32),(R (R Z5795 u63 63) u103 103),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6654 u116 116),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3489,Z7559,Z3489,Z3489⟩⟩,⟨⟨Z491,(R Z5246 u63 63),Z491,Z491⟩,⟨(R u29 Z1473 29),Z5996,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),(R Z6835 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3794,Z7789,Z3794,Z3794⟩⟩,⟨⟨(R Z747 u16 16),Z5422,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6191 u28 28),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2778,Z7093,Z2778,Z2778⟩,(R Z4247 u62 62)⟩,⟨⟨Z1023,(R Z5594 u56 56),Z1023,Z1023⟩,⟨(R u109 Z2115 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7323,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4659 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R (R Z5645 u48 48) u62 62),Z1112,Z1112⟩,⟨(R u98 Z2177 98),(R (R Z6510 u28 28) u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3255,Z7380,Z3255,Z3255⟩⟩,⟨⟨(R Z270 u8 8),(R Z5155 u62 62),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,(R (R Z5826 u62 62) u103 103),Z1344,Z1344⟩,⟨(R u109 Z2317 109),Z6715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3569,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z550,(R Z5293 u48 48),Z550,Z550⟩,⟨(R u93 Z1499 93),Z6050,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),(R Z6889 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4130,(R Z7835 u116 116),Z4130,Z4130⟩⟩,⟨⟨Z921,(R (R Z5486 u62 62) u103 103),Z921,Z921⟩,⟨Z1826,Z6274,Z1826,Z1826⟩,⟨(R Z2838 u103 103),Z7164,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4347⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4703 u48 48) u62 62),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1149,(R Z5689 u56 56),Z1149,Z1149⟩,⟨Z2218,(R Z6580 u116 116),Z2218,Z2218⟩,⟨Z3351,(R (R Z7504 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z315,(R (R Z5183 u48 48) u56 56),Z315,Z315⟩,⟨Z1380,(R (R Z5852 u62 62) u63 63),Z1380,Z1380⟩,⟨(R u109 Z2358 109),(R Z6771 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3619,(R Z7671 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z580 12),(R Z5323 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6092,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2616 113),(R (R Z6971 u28 28) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4171 u48 48)⟩,⟨⟨Z960,(R Z5516 u48 48),Z960,Z960⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6378 u116 116),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u60 Z2950 60),(R (R Z7227 u28 28) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R Z5773 u63 63),Z1191,Z1191⟩,⟨Z2238,(R Z6616 u104 104),Z2238,Z2238⟩,⟨Z3452,Z7537,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z408 1),(R Z5217 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5958,Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R Z6810 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3715,(R (R Z7770 u104 104) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z694 u16 16),(R Z5381 u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6150,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2763,Z7039,Z2763,Z2763⟩,Z4215⟩,⟨⟨Z990,(R Z5567 u48 48),Z990,Z990⟩,⟨Z1987,(R Z6426 u116 116),Z1987,Z1987⟩,⟨Z3037,(R Z7281 u116 116),Z3037,Z3037⟩,(R Z4507 u62 62)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5111 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1281 93),(R Z5801 u63 63),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2273,(R Z6662 u116 116),Z2273,Z2273⟩,⟨Z3500,(R Z7571 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z503,(R Z5253 u48 48),Z503,Z503⟩,⟨(R u29 Z1483 29),Z6004,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3809,(R Z7799 u104 104),Z3809,Z3809⟩⟩,⟨⟨Z776,Z5436,Z776,Z776⟩,⟨Z1787,(R Z6212 u116 116),Z1787,Z1787⟩,⟨Z2783,(R (R Z7107 u28 28) u88 88),Z2783,Z2783⟩,Z4258⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5615 u62 62),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u109 Z2128 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7335 u88 88) u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩,(R Z4602 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4671 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R Z5664 u103 103),Z1119,Z1119⟩,⟨(R u98 Z2182 98),(R Z6516 u28 28),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z3261 u128 128),(R Z7386 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u72 Z284 72),(R Z5161 u56 56),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1348,(R (R (R Z5831 u48 48) u63 63) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2321 109),(R Z6725 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3575,(R Z7653 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z556,(R Z5298 u48 48),Z556,Z556⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z6058 u28 28),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u49 Z2577 49),Z6904,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4138⟩,⟨⟨Z926,(R Z5493 u63 63),Z926,Z926⟩,⟨Z1836,Z6286,Z1836,Z1836⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7177 u28 28),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,(R Z4366 u63 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4718 u56 56) u63 63),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R (R Z5700 u48 48) u62 62),Z1155,Z1155⟩,⟨Z2222,Z6588,Z2222,Z2222⟩,⟨Z3359,(R Z7508 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5189 u56 56) u63 63),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1385 u28 28),(R (R Z5858 u56 56) u62 62),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2362 109),(R Z6794 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3645,(R Z7683 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5334,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z6114,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2651 u56 56),(R (R Z6976 u88 88) u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4183 u62 62)⟩,⟨⟨Z969,(R Z5527 u48 48),Z969,Z969⟩,⟨(R Z1946 u34 34),Z6390,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2979,(R Z7239 u28 28),Z2979,Z2979⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5090,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R Z5778 u63 63),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2242,(R Z6632 u116 116),Z2242,Z2242⟩,⟨Z3458,(R Z7543 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z446 65),Z5228,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u80 Z2474 80),(R (R Z6818 u28 28) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3722,(R Z7774 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u80 Z711 80),(R Z5401 u62 62),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u98 Z1752 98),Z6162,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2770,(R Z7083 u88 88),Z2770,Z2770⟩,Z4227⟩,⟨⟨Z996,(R Z5575 u62 62),Z996,Z996⟩,⟨(R (R Z2052 u8 8) u48 48),Z6434,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨Z3043,Z7307,Z3043,Z3043⟩,(R Z4559 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5122 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z5807 u48 48) u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6676,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3527,Z7598,Z3527,Z3527⟩⟩,⟨⟨(R Z508 u76 76),(R Z5273 u56 56),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),Z6012,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6857 u104 104) u116 116),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3821,(R (R Z7804 u104 104) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z5446 u103 103),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1799,Z6228,Z1799,Z1799⟩,⟨Z2806,(R Z7114 u88 88),Z2806,Z2806⟩,(R Z4294 u48 48)⟩,⟨⟨(R u93 Z1070 93),(R Z5624 u63 63),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2157 u34 34),(R (R Z6472 u88 88) u116 116),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u60 Z3066 60),(R (R Z7345 u28 28) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4619 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24890 ok24890)
