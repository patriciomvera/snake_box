import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 10920724719606016802824) (lf 6641539521041959993372) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15638012103) (lf 9372081019704308629600) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 1153003977105915912) (lf 15906726091) (lf 15906726091))) (node (node (lf 9195012228) (lf 1008895937198424092) (lf 9195012228) (lf 9195012228)) (node (lf 8781505959783715651726) (lf 9297933719155262193694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 698139315632504846) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 6493992582353198022670) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 7896125292435443646508) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 1153060609606910172) (lf 7969786164642314584102) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10551960965571011592206) (lf 900806791724777488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 123157382692916) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 9371720694350722990108) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 7305703361494888349704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740152582155) (lf 810734798842003486) (lf 24740152582155) (lf 24740152582155)) (node (lf 16174686381) (lf 8264961087021922041886) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854691524) (lf 140754333843470) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662547) (lf 6494001592850987663380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 139649520484396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1130531060959739942) (lf 6510321693) (lf 6510321693)) (node (lf 17249067233) (lf 8707691961886615994416) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351843) (lf 11543085072) (lf 1351843) (lf 1351843)) (node (lf 140750240546992) (lf 117659958689846) (lf 140750240546992) (lf 140750240546992)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 85766403489808) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 1130534357481406472) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007367613317292) (lf 8560181037701221892104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774704907278172292) (lf 878297596391964716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 9371909846634584522782) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 738675561106538518) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 8560117995003019984918) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 8265060175009817395246) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 1130512369932877872) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 1153029269094957112) (lf 3449251) (lf 3449251))) (node (node (lf 3691372583) (lf 918834384642424848) (lf 3691372583) (lf 3691372583)) (node (lf 13490495621) (lf 9371954905720602493000) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 1062977065811017832) (lf 7986815079) (lf 7986815079)) (lf 3342667))) (node (node (node (lf 10134560903) (lf 131948912074768) (lf 10134560903) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 9371909845535072895004) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040648847) (lf 792710508485935116) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 6789194529629104635916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 819750800632234030) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296319124) (lf 7527082324569524437036) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272279) (lf 140754333909014) (lf 15101272279) (lf 15101272279)) (node (lf 1144050110474928310) (lf 7969741127546529169444) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 237595) (lf 1144052856904466556) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 972878684984377400) (lf 193520556818524) (lf 193520556818524)) (node (lf 3424537) (lf 9076861041537218084932) (lf 3424537) (lf 3424537))) (node (node (lf 3825606695) (lf 1135019264605519888) (lf 3825606695) (lf 3825606695)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 140754334629998) (lf 16577781927) (lf 16577781927)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 8855148809891132719132) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 139654889193596) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7969732104954111623176) (lf 1941613) (lf 1941613))) (node (node (lf 13422895238) (lf 1080971123422527516) (lf 13422895238) (lf 13422895238)) (node (lf 3288719405) (lf 8264925058224903012382) (lf 3288719405) (lf 3288719405)) (node (lf 14564352149) (lf 828747553117241358) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347177) (lf 6789194530728616263694) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 963880282359513160) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8265105209906579554348) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 140754334023716) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529086) (lf 1153018272770555942) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579351) (lf 1080950779503951888) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 9298239976024551850036) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 7895990175650529263644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1130504670667014152) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1153018270757289992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42333143965709) (lf 918841536971112478) (lf 42333143965709) (lf 42333143965709)) (node (lf 3557187603) (lf 109961766567966) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269451923604) (lf 792718756500865044) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16309182643) (lf 1153040261795479572) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 1144026463994478659) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 1130534359494672422) (lf 1843421) (lf 1843421)) (node (lf 17248952545) (lf 7305793455477668479024) (lf 17248952545) (lf 17248952545))) (node (node (lf 1351717) (lf 963865983540641808) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9298167919530025418806) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 140754334302278) (lf 15906709733) (lf 15906709733)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 94568939094032) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 9297978754052024352796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663175) (lf 1130538755527983112) (lf 1663175) (lf 1663175)) (node (lf 69826438291503) (lf 8707908112678497615880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980775231620) (lf 918828892922937388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 9371954882630858309662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 828747553654112278) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 1153022669743390742) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972877333) (lf 1135039058432458864) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 8855401021365870575662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 1130531061630828592) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 9076770962947600744504) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 1135007169977434128) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130537662458789992) (lf 7449927751) (lf 7449927751)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221931) (lf 131951865233436) (lf 131403519221931) (lf 131403519221931)) (node (lf 1974477) (lf 882790748511567884) (lf 1974477) (lf 1974477)) (node (lf 1974385) (lf 9076590794773249785868) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 1080971124630487086) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 9297969755648862617644) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687688) (lf 1130500274499485732) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 6789194542823244169252) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 810733698323546128) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 8265042163909842763828) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1062950677531951160) (lf 1843421) (lf 1843421)) (node (lf 3473693) (lf 9076861042636729712710) (lf 3473693) (lf 3473693))) (node (node (lf 7046897703) (lf 1080987063388209168) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745223) (lf 9298167937122211463254) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 6789032397843495747592) (lf 7047258185) (lf 7047258185)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 1130481580922486792) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 6494001586253917896712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 1134992876326379548) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 16443482329) (lf 1130522263255973902) (lf 16443482329) (lf 16443482329)) (node (lf 16175177905) (lf 9076626824669780443150) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339626131) (lf 1135017070347386952) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 9371909854331165917228) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1130504672680280102) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 1153029267886997542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302685) (lf 783720896249823248) (lf 1302685) (lf 1302685)) (node (lf 1564857) (lf 7896107283534492270646) (lf 1564857) (lf 1564857)) (node (lf 1990851) (lf 140750642962500) (lf 1990851) (lf 1990851)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 9297942725255005323292) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 8560117987306438590472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 8265060166213724373022) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279156) (lf 6494001593950499291158) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782145171) (lf 14362632278) (lf 118209782145171) (lf 118209782145171)) (node (lf 466997) (lf 8264961095818015064110) (lf 466997) (lf 466997)) (node (lf 1810589) (lf 140754334040102) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 8560181059691454447664) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 1135002771930857488) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9372026953419035902006) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130533263338471512) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 107214061027344) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 8265060165114212745244) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958087) (lf 639588121155059724) (lf 1958087) (lf 1958087)) (node (lf 140203907735783) (lf 5460875833932270125068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603766799) (lf 1080971124496269356) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 138549069316126) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 1130522263792844822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 8781623039076013375510) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825377289) (lf 1144046259834699888) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 123156980039726) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130537658700693552) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 1153051259327840312) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531652258) (lf 1008916274136809488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 9298122895628379537484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1071986464089030764) (lf 16040927463) (lf 16040927463)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 139651063988240) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 9372080982320913285148) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101173961) (lf 1130522263121756172) (lf 15101173961) (lf 15101173961)) (node (lf 62129722695729) (lf 1153030365653811212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035244958226898321416) (lf 1135014320159031342) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 1130511269615927332) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 8560118002699601379364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164980977407000588) (lf 1080949679992307728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 2105569) (lf 1130537659237564472) (lf 2105569) (lf 2105569)) (node (lf 3408159) (lf 1153051261475323992) (lf 3408159) (lf 3408159))) (node (node (lf 7046832165) (lf 16107044880) (lf 7046832165) (lf 7046832165)) (node (lf 48933166948361) (lf 9372026971011221946454) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 6789041405042750504968) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 1130485978969063432) (lf 14564270217) (lf 14564270217)) (node (lf 110016382146554406048989228) (lf 8707610875103090622472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 774706001822973982) (lf 13624500363) (lf 13624500363)) (node (lf 7583703057) (lf 98966650126366) (lf 7583703057) (lf 7583703057)) (node (lf 16443449493) (lf 1071941932995690510) (lf 16443449493) (lf 16443449493)) (node (lf 9445818464107210014896) (lf 9076861011850404134926) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312389) (lf 963882476215304259) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 9371954890327439704108) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1130512369261789222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 9076861025044543668262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 918828887084204048) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 112162400469046) (lf 1515697) (lf 1515697)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 1130531058946473992) (lf 13758980293) (lf 13758980293)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293049477) (lf 1135014319085289502) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 8265105202209998159902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 1062934734143586324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 9076590800270807924758) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145159) (lf 1144031961552699459) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 7896107279136445759534) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 1130504673351368752) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 1153049059767681072) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 1080962874132037648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940559313576148996) (lf 8855401035659521736776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1130538760896692312) (lf 16443547813) (lf 16443547813)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 9371864809538799108124) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958031) (lf 1130493675819008012) (lf 1958031) (lf 1958031)) (node (lf 16175194287) (lf 7969669056758351577100) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 1144008871808172067) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1130533258909286422) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 1153052356557783062) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1261038683465875464) (lf 17046986878) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1400987) (lf 9372026949020989390894) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 140754334122032) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 1153030369411907652) (lf 3490065) (lf 3490065))) (node (node (lf 3288653861) (lf 1144024264971190288) (lf 3288653861) (lf 3288653861)) (node (lf 15503909063) (lf 9298167931624653324364) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 140753327317100) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 139273) (lf 878297595318222876) (lf 139273) (lf 139273)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 1130533258238197772) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107241) (lf 1153051256375050252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225005488064790536) (lf 1008905279020490804) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93694038668630720082395158) (lf 7527172396562072010796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 1044925283906158628) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 9076861023945032040484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832345229) (lf 774706000279355408) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 117659824472116) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9076870070726705397868) (lf 3178789) (lf 3178789))) (node (node (lf 3825606665) (lf 17046683664) (lf 3825606665) (lf 3825606665)) (node (lf 12101532535098123517960) (lf 9298240000213807661152) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131957033582792) (lf 1153002877594271752) (lf 131957033582792) (lf 131957033582792)) (lf 3178861))))) (node (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 10920940896786848202788) (lf 7526983236581629083676) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13490512009) (lf 138554572243056) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 1008913529384468508) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 9371720695450234617886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 6789140487533087719438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1144014369366499382) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 8560081975002093977638) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399830) (lf 918821190502694928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 6715398554930970476572) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328511995280900106) (lf 792718755695558664) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307900154029) (lf 7969786148149640167432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944059559941) (lf 900806791725080606) (lf 15944059559941) (lf 15944059559941)) (node (lf 131953275027628) (lf 8855256897381701435422) (lf 131953275027628) (lf 131953275027628)) (node (lf 990910679371776148) (lf 738675560972320788) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662515) (lf 6789194534027151147028) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 13691805772) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686305) (lf 8781478938181588418608) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368227) (lf 1135001672419213328) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9371909859828724056118) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1130537660177088582) (lf 7315693605) (lf 7315693605)) (lf 3440955))) (node (node (node (lf 13221601413) (lf 107212852920336) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 7527091322972686172188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480269) (lf 1098963530357309448) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 1153030365385375752) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 878300894926897196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 8855446048566051340318) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 747682760361295894) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 8707691947592964833302) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851398) (lf 16107044899) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 112161863598126) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 972874286937866288) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 7969885253729721565240) (lf 3482023) (lf 3482023))) (node (node (lf 3154436103) (lf 963870381587218448) (lf 3154436103) (lf 3154436103)) (node (lf 15369609413) (lf 131954818023496) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 131954482479120) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 8855446047466539712540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 1130500272888872972) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 7969786150348663422988) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 8264952087519248678956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384969) (lf 747687708499165220) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 8560036937906308562980) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 711654505045000208) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818520) (lf 1130522266074546232) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375389) (lf 1153051260133146692) (lf 3375389) (lf 3375389))) (node (node (lf 3288653833) (lf 1080981565829988368) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 139651667968076) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 140754334679156) (lf 15503777959) (lf 15503777959)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 86871887822876) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 698134917183275016) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930667) (lf 8560027915313891016712) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13422895236) (lf 10940022812) (lf 13422895236) (lf 13422895236)) (node (lf 26941189365777) (lf 8855220868584682405918) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443400389) (lf 891797947900542990) (lf 16443400389) (lf 16443400389)) (node (lf 16175177961) (lf 8560081961807954444302) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946329107) (lf 963880277192015939) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 8855401020266358947884) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 792724804284579878) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 8560118003799113007142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095695) (lf 10603446288) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 90673421184014633310388236) (lf 8264925057125391384604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 882790748243132424) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 7231952413996934955016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217707533) (lf 963857187447791646) (lf 42334217707533) (lf 42334217707533)) (node (lf 7717953587) (lf 9298059819944828796958) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269854576788) (lf 1130500273425743892) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056519836713138) (lf 9076861015148939018260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 1144026468625399884) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 98967723868206) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124345056) (lf 8560172052492199690288) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 3557138469) (lf 1008901980485435408) (lf 3557138469) (lf 3557138469)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1044953871208480856) (lf 16443580645) (lf 16443580645)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 94562496643088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693858444) (lf 109961632350236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958091) (lf 140747891343368) (lf 1958091) (lf 1958091)) (node (lf 110621361578709332567834670) (lf 1153049057083326472) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828892453707908) (lf 918841537910636588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130504671606538262) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1153029266813255702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825393673) (lf 1135039055815114819) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 117659421818926) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1062946279485440048) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 1153040264211398712) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 1144014369366392848) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 8265105227498765598796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 1108013062084804712) (lf 7986798663) (lf 7986798663)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 138546787147792) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155303) (lf 9298239962830412316700) (lf 105015240155303) (lf 105015240155303)) (node (lf 1843401) (lf 891797947766325260) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 1153018271025725452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854093) (lf 11678277678) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 828752501791981604) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 7969786163542802956324) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 819740897712504848) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 109963242962996) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 1130533261190987832) (lf 17248821465) (lf 17248821465)) (node (lf 3490077) (lf 1153051260267364422) (lf 3490077) (lf 3490077))) (node (node (lf 7046750217) (lf 15033171984) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 9371954913417183887446) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 8559919828922833928200) (lf 7584161865) (lf 7584161865)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 6641602571436743295004) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 698139315229851656) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 6789149491433807593480) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 7527082316872943042590) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832836757) (lf 1044920335231418382) (lf 14832836757) (lf 14832836757)) (node (lf 17248952553) (lf 1153022669206519822) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 1144024264971190307) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 8855446056262632734764) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 882796796832153638) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 1153040263003439142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843359) (lf 810742494416699408) (lf 1843359) (lf 1843359)) (node (lf 17248542905) (lf 8265042165009354391606) (lf 17248542905) (lf 17248542905)) (node (lf 1990819) (lf 140750642700356) (lf 1990819) (lf 1990819)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 9371729701549977747484) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153092) (lf 972862740790706184) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307497500845) (lf 1153022668803866632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1130522263658627092) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 6789149499130388987926) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 8855256906177794457646) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 828759092217905179) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8560262124484747264048) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436549) (lf 1144009971319816208) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1071975468972752984) (lf 15906676933) (lf 15906676933)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 107214463729680) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 8855355975473992138780) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630351) (lf 698139315498287116) (lf 1630351) (lf 1630351)) (node (lf 132507192058031) (lf 6789041407241773760524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81604190059559036492267526) (lf 11544059948) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 139648580960286) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 1044920335768289302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 1153040261929697302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972860937) (lf 16912769148) (lf 5972860937) (lf 5972860937)) (node (lf 1466539) (lf 9298167915131978907694) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1130538758212337712) (lf 2089183) (lf 2089183)) (node (lf 3375377) (lf 1153052358839484472) (lf 3375377) (lf 3375377))) (node (node (lf 1035923583015338118) (lf 1080973869248479248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 9371909871923351961676) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 878288799225069596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174915785) (lf 1044920335097200652) (lf 16174915785) (lf 16174915785)) (node (lf 13577312605488510992432) (lf 1153040261258608652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1224988445433233416) (lf 1144009973803499566) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 100067101294636) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 891802896575283236) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 1153022670682914852) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038606868) (lf 10469212176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 9298077846437966217268) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 1153052360986968152) (lf 3440927) (lf 3440927))) (node (node (lf 3825508361) (lf 1135039055815114768) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 8559928836122088685576) (lf 131957033582820) (lf 131957033582820)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 738675560167014408) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1153012773199069192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 9297969747952281223198) (lf 11879702701) (lf 11879702701)) (node (lf 14832672917) (lf 1130534357884059662) (lf 14832672917) (lf 14832672917)) (node (lf 1990771) (lf 1153052356020912142) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 1008918473160097827) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 972868789379727398) (lf 1810525) (lf 1810525)) (node (lf 141304359002353) (lf 1153052357631524902) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 319523) (lf 963864884028997648) (lf 319523) (lf 319523)) (node (lf 17248493745) (lf 9298077847537477845046) (lf 17248493745) (lf 17248493745)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 8855247889082935050268) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906480331) (lf 1062934733338279944) (lf 15906480331) (lf 15906480331)) (node (lf 8855504637150434525356) (lf 8707745983091911983112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093893) (lf 1144001175226966046) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130533258775068692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1153018271696814102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 819742003734659206) (lf 1144031966183538774) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 8265042160611307880494) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 882802294390292528) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 9076861030542101807152) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 12080021520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940561512599404548) (lf 117661166649416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 140751985139800) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 4764917767) (lf 112155286855696) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 8265105201110486532124) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 747682759690207244) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 6493992581253686394892) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 1144008871808360492) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1071941933532561430) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 1153056754604359702) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1261056277933637652) (lf 17046683715) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 882806692436803640) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522833) (lf 8560262135479863541828) (lf 3522833) (lf 3522833))) (node (node (lf 3825524773) (lf 1008918473160097808) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 9371954907919625748556) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 140754334613612) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 4899086345) (lf 900827138327379996) (lf 4899086345) (lf 4899086345)) (node (lf 7010555477762724118670) (lf 8264916051025648255006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12470512451469747699730) (lf 1071941932861472780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303419363565) (lf 6493929531958414721038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 1144013269854871604) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265042159511796252716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1130531060825522212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 1153051257985663012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 783713199668314128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564855) (lf 9298122882434240004148) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 1153056760509939822) (lf 3227941) (lf 3227941))) (node (node (lf 7046897713) (lf 1144052852273938448) (lf 7046897713) (lf 7046897713)) (node (lf 13490512069) (lf 9372026976508780085344) (lf 13490512069) (lf 13490512069)) (node (lf 131957033566408) (lf 6493929528659879837704) (lf 131957033566408) (lf 131957033566408)) (lf 3244397))))) (node (node (node (node (node (lf 548875) (lf 3244399) (lf 548875) (lf 548875)) (node (lf 10920940896786848186376) (lf 7895918118056491204636) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 128107668906183) (lf 139654083887216) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 6493992579054663139336) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 1080953531236483100) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 7527055295275178770462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 747682759824424974) (lf 14564352197) (lf 14564352197)) (node (lf 17248952559) (lf 6494001589552452780046) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161207443) (lf 918844280247222339) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 112161729380396) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 1130538757407031332) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 8707655927592038826022) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 963857187447488528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7379481341585722294300) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 1130500272620437512) (lf 1679563) (lf 1679563)) (node (lf 139104396091621) (lf 8560081958509419560968) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740152582149) (lf 900827138461597726) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691476) (lf 747682760227078164) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880275) (lf 1153018271562596372) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691241495) (lf 1135019264605519939) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165)) (node (lf 17249050865) (lf 9076626843361478115376) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 1144008871808172048) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 8855446061760190873654) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130538759688732742) (lf 7852564549) (lf 7852564549)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 86865915133968) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 8264961085922410414108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1130537656016338952) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 8560262102494514708488) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891447050372) (lf 900827139401121836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 8781478923887937257494) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675913) (lf 16107044931) (lf 1543675913) (lf 1543675913)) (node (lf 1007679) (lf 9298077843139431333934) (lf 1007679) (lf 1007679)) (node (lf 8523603999) (lf 1130522265537675312) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 9076689898154307928120) (lf 3514795) (lf 3514795))) (node (node (lf 6912598055) (lf 1080963973643681808) (lf 6912598055) (lf 6912598055)) (node (lf 13758931077) (lf 9372026963314640552008) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 1071984265065775208) (lf 7047274535) (lf 7047274535)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 1335312) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 123155772080156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679561) (lf 828747552983023628) (lf 1679561) (lf 1679561)) (node (lf 17114718383) (lf 8560081960708442816524) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 918829992434565166) (lf 11745353871) (lf 11745353871)) (node (lf 1098979476296204436) (lf 8855247897879028072492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509769) (lf 1130494776941264932) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 8707610890496253411364) (lf 1040507) (lf 1040507))) (node (node (lf 1286299) (lf 774704900767711248) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 100067638165556) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802136) (lf 1044936279022436408) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391773) (lf 8560262136579375169606) (lf 3391773) (lf 3391773))) (node (node (lf 7046832167) (lf 14362001424) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 8855446079352376918102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 140754334695542) (lf 1908841) (lf 1908841)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 9297870667660967264284) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1130480481410842632) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478797) (lf 8707601867903835865096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 10469531676) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 95668115193886) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1130512367651176462) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856689) (lf 1153018271159943182) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29139004465171) (lf 1080973874818842696) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1130500274633703462) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 8707691956389057855526) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579343) (lf 1134993975837704208) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 138550545711156) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1107993270875504708) (lf 1925315) (lf 1925315)) (lf 3506477))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 8855220867485170778140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1130511267736879112) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 7305739390291907379208) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 9371846796239801221150) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 828747553519894548) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1153052356423565332) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 1080981571400237142) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 7527091332868290822190) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 1130538757541249062) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 1153029268558086192) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1080959575597105168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130531064315183192) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 1105927) (lf 107213926793232) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9371846795140289593372) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 140754333794312) (lf 1663119) (lf 1663119)) (node (lf 13503521126143666995246) (lf 9076861008551869251592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 963877534184423468) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 9298239963929923944478) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 882790749182656534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 7969885235038023893014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972877321) (lf 1135039060579942512) (lf 5972877321) (lf 5972877321)) (node (lf 1564843) (lf 9298122879135705120814) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1130533260654116912) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1153049060304551992) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427527) (lf 918844280247222288) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736542807803314182) (lf 8855401037858544992332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1130538761970434152) (lf 7986798631) (lf 7986798631)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 138551552344080) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 138548935098396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1974473) (lf 1130512367516958732) (lf 1974473) (lf 1974473)) (node (lf 62129856946225) (lf 1153022669072302092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854089) (lf 13087653934) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508519) (lf 7527091331768779194412) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1130504672546062372) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 8560081973902582349860) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 900805692213133328) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 1071957876786708536) (lf 1843417) (lf 1843417)) (node (lf 3522845) (lf 1153049062452035672) (lf 3522845) (lf 3522845))) (node (node (lf 3825606693) (lf 1135030259721961488) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 131955757547606) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1152998479547695112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 6715389547731715719196) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 1130484879457419272) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 7969741112153366380552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 1144000075715338268) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 7896017198347805163550) (lf 3288702993) (lf 3288702993)) (node (lf 16443449541) (lf 1062934733740933134) (lf 16443449541) (lf 16443449541)) (node (lf 16175145137) (lf 1153040261392826382) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147925139) (lf 1144024264971190339) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 123156845821996) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 8707908129171172032550) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843357) (lf 819749693805658128) (lf 1843357) (lf 1843357)) (node (lf 1564849) (lf 8265060179407863906358) (lf 1564849) (lf 1564849)) (node (lf 8929278100447367282850) (lf 140754334285892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 6715425576528734748700) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249052438445024641036) (lf 1130522262853320712) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127393965) (lf 7305793433487435923464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 13087522846) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 112160789856286) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 6789194535126662774806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416630964) (lf 100067235512366) (lf 12416630964) (lf 12416630964)) (node (lf 14832738461) (lf 828759098861748272) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 9002983982254581809200) (lf 3227907) (lf 3227907))) (node (node (lf 810742502000967812) (lf 900818886352863248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940561512800755778) (lf 139650191573046) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901)) (lf 3211591))) (node (node (node (lf 1543626759) (lf 109955994902544) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 112160655638556) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958111) (lf 698140415009931276) (lf 1958111) (lf 1958111)) (node (lf 17114734831) (lf 1152999579327774732) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961376916589078724614) (lf 13087637548) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973625493) (lf 6641611587432091074604) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1130531059885998102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 1153049058022850582) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155861) (lf 16912449603) (lf 5973155861) (lf 5973155861)) (node (lf 1466523) (lf 9371954891426951331886) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 140749299908635) (lf 1826975) (lf 1826975)) (node (lf 3408145) (lf 7969885260326791331908) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981061849222) (lf 13422362640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1108015261108060268) (lf 15638257863) (lf 15638257863)) (lf 3391835))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 6715389548831227346974) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429390024) (lf 1130531059214909452) (lf 131956429390024) (lf 131956429390024)) (node (lf 1657386792662171696) (lf 1153049057351761932) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1225005488064806924) (lf 918841538447507508) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 65424633258007) (lf 9297978762848117375020) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007711) (lf 1130512369127571492) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675216444) (lf 8707908128071660404772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606860) (lf 1134992876326060048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 8265105214304626065460) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 140749837656120) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 1153056759033544792) (lf 3473695) (lf 3473695))) (node (node (lf 7046897701) (lf 1144046255204073488) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 139652339056726) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1152999579059339272) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3228023) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 1130493675550572552) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 6789194527430081380360) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 7527091324072197799966) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443482261) (lf 1130537656418992142) (lf 16443482261) (lf 16443482261)) (node (lf 7986913395) (lf 6493929535256949604372) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 1080976068271767587) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 9372026947921477763116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1130522264866586662) (lf 6510321741) (lf 6510321741)) (node (lf 17249067261) (lf 7969822198936891752496) (lf 17249067261) (lf 17249067261))) (node (node (lf 352291) (lf 1008900880973791248) (lf 352291) (lf 352291)) (node (lf 2105529) (lf 8265105215404137693238) (lf 2105529) (lf 2105529)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 131954482479139) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 98966515908636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 1130533257969762312) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368015970476) (lf 1153029265873731592) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 1144021518340046878) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 117658348077086) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 1071941933398343700) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 7305739397988488773654) (lf 16980549813) (lf 16980549813))) (node (node (lf 963857191810515078) (lf 15033720928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 109962840309806) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1130511270421233712) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 1153052358302613552) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 1135006070465789968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963909) (lf 9298122893429356281928) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 140751984877656) (lf 1892455) (lf 1892455)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 112163272884240) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 8855401011470265925660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040681615) (lf 1130494775330652172) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 6789140486433576091660) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1144021519279570988) (lf 11745222795) (lf 11745222795)) (node (lf 828761849185206420) (lf 95669054717996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401673) (lf 1130537656955863062) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 6494001601647080685604) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1261056277933637640) (lf 17047249022) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056347) (lf 139649654702126) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 1130511270958104632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 1153040265016705092) (lf 3375385) (lf 3375385))) (node (node (lf 2617548809) (lf 1080976068271767568) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 131955086458956) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1099009161364930670) (lf 16040911015) (lf 16040911015)) (lf 3408225))) (node (node (node (lf 4899086345) (lf 918820090991370268) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 8855211861385427648542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 140747891376140) (lf 1761491) (lf 1761491)) (node (lf 16175194349) (lf 6789077437138304417806) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675923) (lf 1144021519816441908) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 109962706092076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 1153060609606975724) (lf 6789194543922755797030) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1302559) (lf 810734797835190288) (lf 1302559) (lf 1302559)) (node (lf 1564847) (lf 9371909858729212428340) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 972885282054144068) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 7046832137) (lf 6346391615862070296604) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147973) (lf 138553498501216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 6789077433839769534472) (lf 7449976939) (lf 7449976939)) (lf 3260781))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 1080949679992627228) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 7895990176750040891422) (lf 1450033) (lf 1450033)) (node (lf 16443449555) (lf 792718756098211854) (lf 16443449555) (lf 16443449555)) (node (lf 16175194289) (lf 1153012773601722382) (lf 16175194289) (lf 16175194289))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9298077842039919706156) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 140748495478820) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 9076590809066900946982) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671546511) (lf 1008893184392282128) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 131953475846196) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 7527055294175667142684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 828747552714588168) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 8781442887394336833544) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 918821190502998046) (lf 24740957921293) (lf 24740957921293)) (node (lf 3691421747) (lf 8265042151815214858270) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070428668052) (lf 1130494775867523092) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880243) (lf 1153022669609173012) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838725143) (lf 1135019269370642508) (lf 5838725143) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7896017207143898185774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 1153022671488221232) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 819750793317302288) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 140750777180230) (lf 6778560549) (lf 6778560549)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 107212987154448) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 100066027552796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1107970729612066824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1153040260990173192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828892453707914) (lf 918828887084204067) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337380) (lf 9298167906335885885470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 792718756635082774) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 9076626829067826954262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825393685) (lf 16107724912) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 8265105211006091182126) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1044931880975925296) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 8560262128882793775160) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 12214255632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 1597456) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510375) (lf 9298167905236374257692) (lf 97318524510375) (lf 97318524510375)) (node (lf 1843405) (lf 1130504670935449612) (lf 1843405) (lf 1843405)) (node (lf 9372026984762366017710) (lf 8707655913298387664908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206178758790) (lf 1008901984982138926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 792723704772952100) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 1153012775078117412) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 783712100156669968) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 9297978767246163886132) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 1153040265150922822) (lf 3440925) (lf 3440925))) (node (node (lf 3825524745) (lf 1135024762163740688) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 5239505895649074839560) (lf 7047274569) (lf 7047274569)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 9371657643955939688476) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 698136016694919176) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 1153011673687425032) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 16443400341) (lf 972862741193359374) (lf 16443400341) (lf 16443400341)) (node (lf 17248952557) (lf 8707691943194918322190) (lf 17248952557) (lf 17248952557))) (node (node (lf 3557007381) (lf 13423370312) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 9298122878036193493036) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 828753601303609382) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 1153022670817132582) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 1144001175226662928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819308721) (lf 139650057355316) (lf 12819308721) (lf 12819308721)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 95667980976156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 891797947497889800) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7969822176946659196936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 80999653353768227677749252) (lf 1080971123556745246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 7896125284738862252062) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675407238955417700) (lf 1153011674626949142) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 466999) (lf 7896026214343152943150) (lf 466999) (lf 466999)) (node (lf 2072797) (lf 140748629696550) (lf 2072797) (lf 2072797)) (node (lf 3187075) (lf 7969885249331675054128) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 11677319184) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9298239977124063477814) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1062968269717995608) (lf 15638241445) (lf 15638241445)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 95668450738192) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060971) (lf 7896125283639350624284) (lf 61026184060971) (lf 61026184060971)) (node (lf 1827015) (lf 698136016963354636) (lf 1827015) (lf 1827015)) (node (lf 132507192090799) (lf 1153051256106614792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25839664226311) (lf 1080958479508570156) (lf 25839664226311) (lf 25839664226311)) (node (lf 99517816152213) (lf 9372026940224896368670) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1130511268676403222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 1153030366324899862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155863) (lf 1144046255204073539) (lf 5973155863) (lf 5973155863)) (node (lf 1564827) (lf 8855446057362144362542) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1071953478740197424) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 9076861034940148318264) (lf 3211535) (lf 3211535))) (node (node (lf 819750800901554310) (lf 963880277192015888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 140754334580840) (lf 6912794663) (lf 6912794663)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 139646432993296) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 139648446742556) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974497) (lf 972862741059141644) (lf 1974497) (lf 1974497)) (node (lf 62129856913457) (lf 8560181039900245147660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175837705) (lf 1135002774548742190) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508503) (lf 7896026213243641315372) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007709) (lf 882795697320525860) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 1153018272636338212) (lf 2072701) (lf 2072701))) (node (node (lf 10478020865789331144716) (lf 1008892084880637968) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 8855355988668131672116) (lf 4228309039) (lf 4228309039)) (node (lf 17248821465) (lf 1130534360702631992) (lf 17248821465) (lf 17248821465)) (node (lf 3359007) (lf 9076861052532334362712) (lf 3359007) (lf 3359007))) (node (node (lf 3288637449) (lf 1144037459110920208) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745221) (lf 9298239994716249522262) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 6493893499862860808200) (lf 132506789404873) (lf 132506789404873)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 698140414741495816) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 8560036922513145774088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 1144021518205829148) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 8264952079822667284510) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564237461) (lf 1130533258372415502) (lf 14564237461) (lf 14564237461)) (node (lf 17248952497) (lf 1153049057485979662) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339626117) (lf 1144024269602144328) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9298167914032467279916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 1153049059096592422) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15033680028) (lf 900814488306286608) (lf 15033680028) (lf 15033680028)) (node (lf 2105535) (lf 8855355989767643299894) (lf 2105535) (lf 2105535)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 7527082315773431414812) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153036) (lf 1044920334828765192) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 7969876220142187741192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 1134993975838007326) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 9298077834343338311710) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 1130531059751780372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 7969786155846221561878) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 1135024766928781398) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 9297978763947629002798) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 828759096714264624) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 1153040263674527792) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049378) (lf 1008905279020367888) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 112163608428616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1130537661385048152) (lf 16443547845) (lf 16443547845)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 109962102112272) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 9298077833243826683932) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826959) (lf 738675560435449868) (lf 1826959) (lf 1826959)) (node (lf 140203907735727) (lf 6493920523659648335884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961448974183116652550) (lf 1135014320024813612) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1062934734277804054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 9076861016248450646038) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5973155849) (lf 16913031292) (lf 5973155849) (lf 5973155849)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 140749300785200) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 8560181070686570725444) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707295297670) (lf 1135017065582231568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 123158993305676) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1130538762238869612) (lf 15638257831) (lf 15638257831)) (lf 3473755))) (node (node (node (lf 73735) (lf 783715955829489692) (lf 73735) (lf 73735)) (node (lf 131403384971407) (lf 7527046288075924013086) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921200) (lf 9076861010750892507148) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1225005488064806920) (lf 1008905279020367907) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 65424633159703) (lf 9371765739143089799212) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 972867689868099620) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 1153049058962374692) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10537312397) (lf 1144000075715018768) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 8855401024664405458996) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 140754334187576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9076861061328427384936) (lf 3490079) (lf 3490079))) (node (node (lf 7046733833) (lf 16912449552) (lf 7046733833) (lf 7046733833)) (node (lf 12101460469257547055112) (lf 131956428636256) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108541542600) (lf 6789068426640514777096) (lf 128108541542600) (lf 128108541542600)) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 9297933718055750565916) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 747682759421771784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 7231916385199915925512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944059559947) (lf 878297595452440606) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686383) (lf 7896026205547059920926) (lf 16174686383) (lf 16174686383)) (node (lf 16443285653) (lf 140747891392526) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 1153003977911222292) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 1080976073842098252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1044926383417786406) (lf 8389402717) (lf 8389402717)) (node (lf 17249067249) (lf 8560118009296671146032) (lf 17249067249) (lf 17249067249))) (node (node (lf 417827) (lf 1080958476085461008) (lf 417827) (lf 417827)) (node (lf 2105521) (lf 8855401025763917086774) (lf 2105521) (lf 2105521)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 89620666875920) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 9297969746852769595420) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 1071941932593037320) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 7969885227341442498568) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 9298122870339612098590) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 140754333892628) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 7969822184643240591382) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870386419851410) (lf 15033172035) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 7896125293534955274286) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 891809493645049904) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 1153055656837546032) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 1144013269854748688) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 123158724870216) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 140754334449752) (lf 7449944167) (lf 7449944167)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 117653516083216) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 117658213859356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 792718755963994124) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 6494001588452941152268) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911367) (lf 810743601377476654) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098979476296319140) (lf 9371729710346070769708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288969) (lf 140747891458070) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 6789149506826970382372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261056277933621256) (lf 1144052852273938499) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1126004372394033306) (lf 7527091336166825705524) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348696) (lf 1130512370469748792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408153) (lf 1153049061109858372) (lf 3408153) (lf 3408153))) (node (node (lf 7046750245) (lf 13690830864) (lf 7046750245) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 9298239989218691383372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1108016360619688046) (lf 16577781959) (lf 16577781959)) (lf 3440993))) (node (node (node (lf 598025) (lf 918841536836894748) (lf 598025) (lf 598025)) (node (lf 8781442908838841073806) (lf 94568603549726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1990867) (lf 140754333827084) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 7969669057857863204878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 918834384642424867) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9371846803936382615596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1130533259848810532) (lf 1810643) (lf 1810643)) (node (lf 1153060609606975708) (lf 7231916401692590342182) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10551816850382935736334) (lf 819741997224149008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564831) (lf 8855446060660679245876) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 1130522266879852612) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 7046897673) (lf 6420178592157042720796) (lf 7046897673) (lf 7046897673)) (node (lf 14564270279) (lf 139653010145376) (lf 14564270279) (lf 14564270279)) (node (lf 16040960235) (lf 9076473698983914684424) (lf 16040960235) (lf 16040960235)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p33298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c40e86c8a19314b4252500d8a7a4032863c37b0641431634185f4a187169435850c18442168421890a4a17f061c09e50bd8aa63e9285dc3e10bed1e7e41a879f069109a6134835ea173160c2f9506b8d3e1b623c0d0b321291d461ce8fca8e9f068c7df44ab8072020a253c4a709fe12aa069c7b7103e1d4406947318b9e01740cd83a5011a0944835873d0e721cc43d387d9104a1ee43c0874f079e071c09580d2a16f00e404050b5879a42ce06b90670f6d42c62d590af8ba617ca284c50f0a121332819c5f30b2a084c32782808f5b1eb4412805d206542b601b8080a15700dc04150a98a1e133284ec3ab00864272853c24d0c9942962fe8618a14705dc06150658baa0eb42029064a14309b4800509f8b0e1624012509d888a0f1a261c4c30a31426e2a68518a1330e8c1dc50978b92193284ac5c90799424e0bb803f01854246029907ea1131a8c1af43198d1a17ca189c31306320d7a3d8c8250fd615da11ac2350c75131626287b087fb17541fe9088a0671ed48194093807e05dc04982330181423e2d485f2a11b17fc31d508b861a0752844c5ad0bed421e1d1802b07714216109835ea107175c80250818346075283fc3a50b9612bc1e7507d84de400283dc47d09ad15be2b784e8a0f33f043da50778dba1b7c2ec9016a0eb162c33344d5874616941dc43cb874a0f2a269c4d30a0e1352839c47d09a141c61d1882500561eb41dc506f807e05dc81e43258b9612d41e7432386460d2c192506d8b5617da835c055011a001a834c03b00ca021a3bfc0d30efe419e40f8750a0cb12fc1ef5063801a002409d5061883a022282fc1630dca14f41bc870b1f16060a82ec54d07a613327dfc0711f7d3f2e1c58fcaa0b710342d685f0828700dc0408013018904fe0a18015027d19060d08041036918f6320857b0c79416637185230156407430b822d20af20b43c5c80f0f1541561048262a0a716ec0de448d891a1462828c09101810c26184830506bd413e1c1831ca09b15e4825c57b0ccd41260558a50a08f046c17050458122039a370c09101891b7636e85850dc1075e2f081d6a0370df480d483985f620e43cec8210f39410e122824b041a030a820c6db0db20c6c267503f861e133a81ec091018540ee23f86aaa0731ed440ac825102940de0d2820d004940d600b8594a067173c1e6c3a5079920661d2805d079d201e4038818a0630ab41af502f834617742ca502d8202047a815c20b04f53e463718f908d4b165437586a50a3120a62e885f28ef3042c003877910461cb239fc8290e7e1f742af43b787460eda3d9c8230f651bce37186f2a053018404146f18dc61bc2350c6eb0d4108d611a835e8d431a8428c50278416025407350258d7a1bfa065c557071a1c5a063c0c70016032a811c6e90a9e1b5438a502182c60dc40928182a03f1ae43598594a03b0da430b86f68e031ba41c0854b0e421c542ec852b0e0217fc80850178a96405a80dc20b05360a0280cc5230c223e4280bc6e90e4240561c08716a02714cc38050118dce1bfc380869f0b621652807c29f0d31022e0d0803b0b720b5c0dd4089811600240444733800e1ccc398500d8ac21c34805cf890fb51d864108760a0130e2c38c50078b5e17d2802c1a3200909ae1d6826aa00b0c2c0ea5003870e1c4a800c1a30bae074a7f6c31b1fd93ffe04a827301cd3ff615a835e9ff70ab418f4ff9830e039c00d813c9fef159452a8ff58156287238cc6e90e31326e1d581a10092009240dc52d0a31200632687f50e77208c40044c58e76206a227c449089e131428c4c999936326428c4ff38b7601241e34ff18fb21ec27f7c1870276006c0734fed8d3e1b7a135c4bf07fe0f7a04dc16b0135099e135826706bd3f967db83b89fab114c7f2476f9faa1dba7f5c64305011d1e3b787471fd31f6c2b04fe78b6a18ea7f2c45105013f8e75d839d1d693f8637481d70bba178438c4fdf8bc207527eec10302753f6e07f813a9fb319947ebc0e505013f5641a87da9fa7046408980249fa3039410582809f9f14b42514fcd8fa215827e5c6e90aa6199438b4fc98346178c0eb4fc78f5e1d3640f874c8ff7207c3fd4fc59f8a2fe43168b169f8b18a431a8b129f871b9c3804fc1904a1eb27dfc5e303a93ef63fd881f0f5d1f3641a87cc9f771d643ee478990561e223e8cf8f0fb91f3e3f287d08e831d043e74fb98a66111a389c6e90e253ede3d688250fed202640486749f6b082c13e4fb38ba617c22fdc48f0a3117e62fc85790bf53ec67c2882e906702743048fa8901b176436d4809906620d440447438e8620327cec3671f393ebe7c488269f5b0c9c1a982849f5706940d3835e9f53082c1234fa78dce18d438147e98dc61fa23b2c0cd0e861d5c07a475990561d923a2c7450eb11e5e41587969f4b0ebc1d8851890af216442b80249f470b2c7cc4fa182121ab42524f9f8c2608b27cec5270c261bda7cdc2ad1f33082c1af4f9782c2149c0b947e98a4e1bd2397c72f0fd215da3c8c80f0f213e5613188090f1f20d43c74f9388fa12927c8c6750dee202c7c7c82b10513e3641a876e9f1720ec3bbc7e50eed3e2641a88329f0f02741234f858e8a1daa7c1c161014e05d47c0c0f51eff1d9441587548acb159458280a91341159605380ad13bd158e2b284eb0ac53df630383590a31) (ReplayFast.packedGroup 6 0x106c7b48f611eee016c25880310b8641641dc402f9dae3dbc2038f3b011a03ac4c083e1005e05f487190b700aa101c79d806500c63da478c84b10b9e094406983cea1c744b476b47318bae16bc84081d303763e6c0dc402f93020f842038f3b01d63b5c7b784031ed2134c258814f130a3d3c0a481231d5600bc39890e31e3100be01c802f00623be47b082d5226f16ec0dd4981880e3cec07580cd1dae3dbc89d91371dae260426e89e49303273c0938980a2770dfc889513789a60194898c083007244b60a48eaa880f4394203912b1edd101e2038f1900c6437c7b091311d5644ec73b802d225a3a648208f79226e3da484a87b51f820ee484c8f770b2e175c20d86950be944ee8968e99080e3c648208f79226e3da484a87b51f82018c8988eab006e021420d8419081e3ddc7b787a91ec144e62dd81b8a26f100c0444407880e3ddc89ac41b0111435611e81b8880f101c7b791311d56077c77c803b21ce052476b441381fa023401683a521aa126a203d0e522623aac0448413080e10747b08f691eee00cc2ce87aca03340643da5133807606d2898c089226210647b75131807244c48738ed6a2630e640a78f4e8f5b1eb484c512da25a44be1cc8f4ea25b44b477c805f224544b60fa81db1eee428478c512b88320222894c05f2159449e1cd8f4ea24b42b473b5123807602027cfc72b07261c62249c2791f3d122624984888937016c24d4fed8bc23fb224ec3af093944861bd83a0a23f157c3d287dca167016484a82552165447615682dca23717840e950a3842616522fdc425085a428a24ec49d0bf5446626d89e4a22f1fdc2f651158b0618da889c555031d3ede7db85ec9f8f16840468031044202c47e383b6a223136c5f6510f8ba216a4886c6790be5442e1cc8e5ca2131a0c4145107870e0d7a882c559032d440e16c84a0a20300cc84c50ff822a041a87ec555070a063a39ac73501ad43ee2d683c6a1ef0ab416f50ed8ba617da862c03309a943060318084a0f3174c83549e3938a04ac4f14fef9fde3bc476f81e51dd11cd68338734a0b341e41e7504180c63f82812c7f50bd940762ab818e99eb10a404d4cf399e633d428c4fad87063eb2396c72d0f5540667e090989ff316a42f84fef9fde3bb40f08ee29fdf07a40fd8edc9fc309bc7cfc5dd03a53e762f183de9f0717541ef42358b6208d2398c0eb0e613df62f09040906b1b8c80c482b86ce3e0a412c36920b1208e0338fee9043019c7fc480f83463f823f9c6ed1ef91fc61b48f9e8fdf0eac87b47ed80be020218dc06d06351f962e890c48fc719b486043198b520c62192c3a506491f66371901c8faf1b9c81247018e02405a0b9c16102e505fe0b1817e830b058c0c246f98dc61be20d6c199035905d60b0817482df05840b7417182c205c21dac3a307690eee1d183ba8307058c0c1418182c606020e3c19b038d0f3e1d283ce8e131b94384470b8dca1c2a383c6e50e0d1f563718f9c8deb1b8c37a43d1874a0f4237bc6e30ded1c36372870c8f530fbc876476d8f521db23adc7a90eb51f1e3f287e28f4f1f943e3473d8f4e1cf239cc7d90e711f1640787c48f7b203c3de4785901e1e123abc80f0ead1eee41087ba8f3320843cc47a590561e9239bc82b0e6d1f0e41587c28f7f20d43df479b906a1e6a3a5c8250e9511ee411847a8f47208c3d1472d90461cb22bbc7f30aed1f4e3f885768f971fbc2bb47c18fda15da27dc7d709f51efe3e984fa8f4b1f5427d447b8f9611ea211c7c108451e8e3df842286931e941a447a18f460d2239bc7a10691001e39b80068e6b1cd4003472d8e5a001a39cc739000d1cf639e8006a12b016484a50f980c242b2848c3eb2121414e0d09052a0771bac81d50138dce404a80ac6e920294016036900484d701bc13550078bae401a7ffc0691ffd041e0b481068d571bac3554217834a085a388c6e90e211c5637487148e2f1ba438b41d38346074a0e8c1a303a105ee0b2817a837b06840de41bb834206ea0dbc1a1036d06e60d081b8839f068c0e746078dda181a37fc6e70dfd1bf637386fc87bf0eb41ef42b9834e0ae20dac1a10369063e0b3818e8e071b9c38147e986d61fa21e3c3ab078d3f7e0368fde8993154c26448058bbe2012841c06d2105428603490a0a0470e1c81140cb8dd2032a7e4c0711f913fce1d58ff29f4f14cc7d350f788820f1a87ac353069a0c7a879c47d0999435e03090d6a1e3018c0d1826d03a543be33585ec87730fbc1dc50ed80660ee2875c5ff0c6d43a601c90e780c2020284ec5b3213943961f080889f370e0c7cd476b8ed60d243f287a4a1c700e4870c06301010c6e07f831aa1bf00f404050dd80c641923c1c7a70f050c6e18d8140a1b70c041af50d980be020a86bc141001a02027efc1a306363f7a86ac7330f69434e28784d6a197068c18685e103a1035609180d483ab068c0ea81d30602099a832c1a320c90ee61d1859d0771126e1d290ca891b126c24641d780da068c18d81d6a1a3170c1e650cf82ee047a845c1a32115433606e8024a19712c41e74fbf83460c347df508b86163efa832c5e12115402630085189fcb08ec1af481f874600ac7f244c98cca4022261c4c90985207603790648913122428c445f88be1462402c3ad00de132c1ef47eb8c9a15dc40188250fd51b262fe864d100a)) (q (ReplayFast.packedGroup 6 0x3e247c68379235e061432191bf819a118a869c54d21a6118a82fc47d0a9a0f4c271905d099e1b0c090905ea11b0d9c05381749deb19f48464ee58a6e3f0a706ce0d1dea07ac77251bd8b7206f2141c66504ff0a0c1a6827e8fb3147439f87d8a377195c8dd50f5a1ea09f28ddc38b0e2d469629591a4a3731e3c12e51b78bc207428dac209051620928d9c483020d46c603481cea35f0de42a2870ca35b153c80a51ab885a026a8d4c09d044d469e2da81b8a2e704248b951a58e4e3f0a83ac58520e9468e29186f6a343072419a519f861601b47ed4feb819a3faa8cec79f0f0e08a28cdd19504c546662a99014a32f16d40db51958eee1e4a8c9c5b90b6a1c0a8c8c209051a08b28c7c6170a461be28c6c5230fb145a62d8908c90171bec12547cf8e721f4a30ec6270c3a165225dc7cf09752026404867509e645a4405518b83920a128c4c6450e19461e361812106451e9e3d384328e4714ac39151858b6e0f1a8c1c5dd03a146067c4870ca2ff077478147238e4645aa8bec24322f716d40dd517986d6149c30486f6a2ef1bec122517588fa133a8b9c6ad05c145c60348024a2df1914404516d8c221bc28b5c62b1f852026404870ca2d31f0c21b516786f21c2c7c58184a2cb1b1c5f65163821e05ca8b0c2e322bf0d4c122515d869a09128adc4f3086d456630b8a6aa2af0df41404487890e14628aac6c70e15454e153879e9ed33da42195151a2a210d23afc75f02b145463e287688f9f1f3c41d47a78f4e20ba8a7c5b9036d453641687c5086d1d7e3ac875ea297090c1078636a29316c4360858b0c6d451e02281b4a28b04843618320a28716bc0db5141815603441458185224b03d482dc7570ee93dde01d81b89e9f16ac79dc5d10cfe17ca78cc6810be93be62d785f29daf174434085f29c9b16ec20587ee892701a4249457b8f3e1e1c1164077808206e2017c0771eee15ec78c802f03d6393203bc02f1c9a15ec78c807703ba3be26ebc68120b501de03b85af1bae442479d4dd7805e39342bd81e31e3115ee0178e4d1bae3ddc8a08f4f21063b5c8928dd71eee45047a7857b1e7600bc7268eab03de3be2755c0451d5545060178e4d0af607e479d46a38d460ae289fc1d31f364202898c31106bd375e0178e4d0af607f479d4dd5808a16e416d81ba8d07085c1af457b80ee17740178e4d1bae375413781d303a2004c2bd86831eee07fc0fb8f4f1df20c1c180835f0462449e30282168af701dc13785dd03a200bc72691310af6199c2a983870e2a44fc7bb85af1df207cc893513f805e39340ff9126a26301dc13785dd03a600240e8802f1c9a375c6ea913f1eee07fc0fb8f4f1df20c1c1809130a27f20a403b513d85ae06ea897c3fb0fdd44b622b85189ef316b420687ef80861fba7b7c4371ed31f1427d445f88b6117a7b0c17720a13aae2d78e9985aa06ea73bc5ab0be120762d383b6879b0f9c1e641d5881a17d20ccc4270c0d02be156832080ef3de40178e4d00ee02bc7bb819903aa39dc020912e833320740cc8f3a903b0f840178e4d03c607bc78c8ef90bae1d2e2d785f683ab02bc7bb802f1c9a075479d81e303f207bc78c8f4f1df2420c02291251dad07560578f77001200bc72681d51e32077477c80451d5600bc7268695080a054c7b74405882e17e21c7c5d5080a17da0eac02f1c9a42848008e99049a013c04680e90f023da42eb802f1c9a375c6ea838f1dae052c0ea8f4e871f00bc7269083103a3d3c0ab8f6e815f00240178e4d03d607fc0fe81f71e323d3c79d8ef9009201140208f611d5639dc1f980af1ed2014c1c78ed70616073c126826d1d3202340748780871f00bc0a28e4c815f00bc72681ff1e9e07ac78c908b028a3b5a03bcf79225a39dc057807683330f8406ac6950bf102be017807f1c9901de0178e4d0052375c6ea807700f202bc7bb838f1df206640ee81ef03e63c6479d8f4f0bae42848418e991dae02340a2814d1d563dbc24b8f61074607540388f69212a1ed43db873320ce03521c7c02f1c9a375c6ea85af037606e43a58ed7227a3c640f381e31e9e3cec118838ea27b01b4398438f9bae3754165838f06bd1d2e0178e4d029605147a782d51d5502be0178e4d00f200a46eb8dd503d607fc0fe81f71e323d3c79d8ef9227a0054038806d00d23da476b8e99028a023484a8eab0f6a0b543a581b5023e08640b680aea27b07542bc81bb03720b2c118826706be0c1c0e7513b8bc6074a898c1b904620d7a896c02f1c9a44b4897cef903de07cc8978f3aa25b00bc726913b1e9e44b478c81eb03c644c289dc02f1c9a07e40ff91319e763ddc11e87aca25b00bc7268dd71baa44c48968f3aa26308f40dc86410af215ec16581d504ce004c0e88217060e0d7a896c1fd1eee16bc84181bb1dae0b54892c1451d5500be895802ea1c700dc87050df8b7206ea3d6c5af0371101e2d280330f59034e23e909a805f00bc2038f3b01a63be44c0c03b21cd034e0f881d903da3ddc78c90831e9d00be0698f6900ca00bc89240d381a63dbc04484071e76106c7bb898103ca3c624c0c3e11dae12c474c805508363ddc2e183cf0f6a3f04031840f1ec21ea485b8eaa81a700bc8948e76805f3b5c7b7802f1d32034c4c050598076020a4c0c05f22610ee601d824a81a73dbc76b802f1d32017c1f0840321be) (ReplayFast.packedGroup 6 0x2322463c5050a26128a340c5d108361a0473b47ff8ffe172422c81fd18e6174463981d5001e00441ac8247069e078c0f781f918b6315c46381d30b5e28623ffc5c903aa1ffc63d8c8903fa11646494c8983fa32246c08049193307bc67c4c8981de0f9c4674c7b88a207f46cc47ff83de1ffa634c5d11bad31960b2810f142d2326282851309511ffe3ff807523ee07541ac824702d21414289816b193601142d781f9119247a425448c983c6343a3ffc1f90b92174407781d5001e00441ac8247069e124c0e988c90b5e1ffc50cc58b2065233e2188fc6919333ac8418cc10d0210140a68cf68fff124c2e8801102d205ac64d85af205e1fcc6448d5b086242ec7e347f386aa144c8328c7a8b930754007801106b2091c28b850d069e14141aa85130fe6233c13e88c903de07f40fc88c70b9234046e287ff1ad9231e1aa851318ae31cc63287ff8b5e175c8328cbc8b93141428b81d50a1a144c3f98359069e233c13e88c903de07f40fc8a19088e0a04013800f0022091c07785c90ffe10c464c47ff844226622e4c5c91b0216843f1843107ce1a6e3ff8ff1076d17262e483a5044217f42eb8c6919d6356c2d785a10fc610c42ca87f9118e1a6c3974c698bae0d54289908320ca31a42d78cbd8b2a31ee8f486aa98d314341e4851309ae33bc6608d03086212d45804a19809231ea464c359069e233c13e85050a1a145c28987f303aa003c0088355119228641d991ed03e207b461b8c270bae16b483285950d5610348364a199192302c1ac81d5069e233c13e8cbd0cda17f41268c2b0fc61fe439d909723e923260ea803b1a4e141428b803d088e0d64123834f119e09f465e81650a1a144c46491ed18d207c40f68d811ab6437484190611b1a33346be84d10966286458080a9133523261ac834f119e075401d8d270a0a145c01c866d0bfa09f412680270a1a144c4648c570fc61fe439d864d0b923f5467948c98cda141428981f1119210c4639841b0bae41b483084a4919316842fe88c90c3132f661f91f1007207c40f68cbd1b8a35b48418cdb20c205246d951f586b20d3c7ea8c2ea3e330fc01d8d00a3db47b4024803d183547b6615803b19dd344e18590629933114c6bc4c7b808e328c0b4816702a205146758cc1061604ea467c8cf18f6326468951c38a3e3cee29f91c29a27306c8fb81fd03a6175c67c4c9998f6233c8fb81ef03e2074c2eb8c3698f7233c63d8c5703e20764639900118b531ee282851703aa00f42238359048e233c693803d18f632646774c7b807a07c40ec8c7b086236048008d12919f141428b816b02d2326c22381d500760d6412388cf1816078c62d81d30bae07f463948cf8442233c64cc43118f72b5c1478998919f30ac0f18d1303a6175c0fe8d8091931ffc1ddcff1077507561ac824723f607541ac824702d20d3c0b58f3b119e349c4648c9904fa068c01291f123ea31ec33688d123da31cc3498c7ca3eb05948fc51f19a4e059443a91f518ed326669391f123fa145c0b4850d02d632640d1802523e70eb42314d279a4e47cc63b48cf9e7607541ac82470a2e05a41a7850502d6111c1d58025034609f48fe8c9923e2349c4678c769a4f08741108cfc9933326412a82511a4d326628b850d0a0a144c6428253193147f60b5816701cd3cee0ea8359048e145c0b4834f0a0a05ac0b38d4b18be353c67391fd044a111c1d58025034609f468591f104b621260738c8683ab0d64123851702d214140b588491a96317c79d8ce723fa111c1d580250346342c2c4858103be351c34081d4a3fb339c112816902d623242188d3b075600940d185811a160f1c20791ef83ba308a79dcc5f1a960d64123851702d20594282816b0342326c01284471a7610c4465887f014e2172467cc5b189e315c128821f23e121261ac8247109211641a78f3b04f63cec0b4816b23fa08848f8829123f647bc8ff80250d02233a8ffc68111a147ee0b4816b23f547f662d81d903ca315c3d68c72a3f706e40d0857f004923260b4816b1192232c01251f7a3ee07640f78c1ea3ef338c0f18c1aa3df47bc0f881e519c547be67c81d91a3d21261ac824702d205ac8f7802518ee068467e821d08b221240758c94a3df0d641238f3b1a4647bc0ec8cfc9e77145c0b4850502d6068c01283ab0afe111c79d8c7723ee06e467e51f782ca08748fd4f3b8a0a145c1d5844723ee087c46591fd1e7607c46394f3b8a0a145c1d58447043e232c8fe857f1e7631f28fec57f075610c48fe8d811e7636428fec21f075619c446886851b2147de2bf816523ee08848fdc8cb23f321d48fac0a9109947b61ac824718ee317c8f691f4a3ef06e462b51f598be079462d51f182d205ac46088bf004947b60b4816b034600941d58c6923e247b48f9c21f18ad47c60d1816902d607f4605803b004a47be2bf81b8a3db0eb463583e508da23128f5c12703011f5e29787d6a3d30b5c0db51e7815a05d28f2c3b1075a133a8f1c5b30b6212828f0c52122c5477e09781350049477629e86e502c214843d251db88fa138c25151bd85b646f28ecc2110501475e14a91d580f203e28e9c629088d4746290908ca39f14848468fbb0abd4736290908d23973eec2b051c98ede158a8e3c56301ea1f9e3ad87e6a38b02ec0bd51c3830a08be3b7855e845708bc19c822aa383))) (q (q (ReplayFast.packedGroup 6 0x31bc0758c8e940b3404424c40f01111cce0b4816502ce03ac1288a87029204946298b2f0666047a091c051009a0d640b2850d069e144c0b38c5f1092321c0748c2300c2018c0328c57198e342c13d8d3f1a86133c0cd85cf0962065c0918a050152119c5574123874a023406883d114521ed409180a30e652a7e6858cc7069e0d540b38d35063a0bac54f80d1165d212602f80671846331c62b814d1a850146028804b1b9616ce2d9803d081e21226e5c0510a0a144c62b90b7094535f60cb8d5b88d60222649c6890be5265e4e6896d015a265a639c1a1007600923c0c50d069e1a2433c87171bba41e46ef45a38bae17ca26ac54522cd014602884d50f0230dc63983590b460d3c229828103c644ec68f4c7389aa1e0461b805118e6168c1ac8169069e05ac6cc8c9304fa356c6cc8c3701de36041f38d7d1b8b315c20f4db383f235926bec16902d6059c42b81ef03f233e46b28045196a05146898cd2992713543c08c370b463714639805102d6059c6be8d8107ce340c0738c929afb01440b4816b1ab7326c64c47818f02168c28b850d1ab617542314d5b8f02168c025868b0b5235f420085f48f0305ac1ac8d5b0486012c34585a302ca0d3c0b380e704fa1e048034d5b9ab605940b38d8d88ce065a6bec5170a1a118a6bcc4170941356e02587f38d1616a485c863a8f53011425445a3809619f43d487f30b523bd42e885a28fe7012c3d484d500a21fcc61b4cef808a46f23f9c5ff03c607bc0fc8d1f19f235940d185dd0b6a47ec3f980110b291ea6025867d09aa01441ac82430b6a1ea46778d5b18e635e42ee81e31a3d35e62288d9900a603bc6bc8dcb0b96078c68f849303a6324c126808d216935e60f181f91a3e41946b24d6d88b209ea6adc5d1009619f41ac82430b6a17ca677c4d500960d641218c370ba216d488647a982d605a464d83e108a233bc3d48c3699df0f8467783e70f523662677c3e11b021ea62e885f089ab012c1ac816902d613546778c431936090c3d44c4388a230ac1f983ed188530ae61783e5185533be02881fd19dd353e0878b2499df33bc679805099df1354028835902d20d3c0b58c9b19de30ac1f28c2f08a60a040f2913b183d2646056899089ab01440fe84d48f5316cc3d44d3b8b1618fa26ac4d51a4f315c6194d03811a03ac85944d580a205a40b584d519de30ac64d8cf383e2306a677c1fd00a1310e2288d788f5310fc77a44d589aa01422e0c053079d13560fe81fb0b3a302c613803103e2079460d8c1f0b821ea426a8c131baa310a2e0d065188e17043d58fc10f661fdc2f6866f187e17748028c17093611446174ccd8bfe40ba028c05102ca0d3c0b38cbd832e31ee2b883a098cb0eac1d6841e80a331940288d4702d2059c63d813d02760c2c1878d0b199a144c26c850d099a0eb40b4816b004a06846774c7b98ca05a40b58cc718f632f41d58cf3004a068c6854cbd89b232f4680c16902ca14142899103023d33ce0288d4702d205ac64d8cef83be339a66dc5b3109131ee63d8c64999b077c0f58ce70076308a63dccc718f600e465ec149195131ee663814d184531a60d7824298cb315c6a14c5b83fe07dc69a8e9919cd233e2d9840b109310fc1e3405180a20eec57c804a8d031a2c2f943bb82d205ac84f4051809616a462f8359077634ec4248c23119e350c1f8868b00a22be42c1863b048601143404af98d16423a3c0c46b032d014634585a900a2168e23285f480a30d641a785d10bae17546a78d0b04fa34fc02885a323fa321c046825b0f01104620885f2919f012c464c68b080921261dd804b1092350c20e868b0bf1212601c85050a261364251468182a632a21ddc04b0b52012401e804719ce308c1dd8ca88b4705ac0b380e9109110463448d56877707cc0ee8d351a16420c2eb8cc703aa05246a141d5882217da025c1d50b46012c69d8049007a339c61183bb03ee07746a38d0b0b5a10442eb85f68777011c654803d0d02308a025c5a318be352c0ea8359048e012c11283bb19cd1a060a98d42877701141d985050a260eec0db85b909510eee0228ca90076308c0b3814502a2331c69a833320c5012e28285170766111c2d18c5f1a9610c40ea8359048e012c01d8045184632a41dd81511a690eee1dd8ca905ae319457043bb87662322025c5050a2e0ecc22385a318be352c21885a103aa0d641238ce70776308c02586811846339c0f98d348d0310c40b38a7700fe077457c8d0b233e331c093814d1602138c6a143bb99ce059450b8027007232a408781ad07761df22e4cc571b5d168e2d181d50d0230ec2e487ff80721dee282851318ae128a340c5a306b2091c0ea8011001e1a040fe8dc08d0307bc67e85af0a2e0d641a781e303f2348c6b485d703a61fcc2ca8607092640ca2e4c049007a33f40f78c3a8b47075462b85a30a26141401e80390945168e0ea85c90ffe1a042d1843123da30ac63481f1186d168e3ff85c903aa0d64123868118ae233c2288c2f186608840138c7b23da30ac0238c130b461dec3a68c5b1913023407580b098f7145c28283b307c6111c57c48cf87c207542e487ff0d02116460780eb119e0f046154c5b88b2303a2d1c5a3035208840d691f703e20b0c2ee8c3720da310a62bc16502ce28662b681968d03302c01e803b0072315c0f88c730d02) (ReplayFast.packedGroup 6 0xf36204841d09990e3e1c7803700120e64028438f8b66022404083e10832106c201804d00be018c680804f071e16d408681b904820f3465a81491b550f360cd85c503ca321c62f8d431a7e104c654438f871e052467b81df1b550e3e65a81df1945043611f91a6809f320468d404b82ce012c1f0838f1b0a043467e80350b4e013c61d84190836100c6d78dc11b3a170c0ef81f51a4635a41e68cd72032126a1e6cd1321cd013e0b28167143217d40258075009e0e3c26c841f021a33f40ee81f31a46420c6b4404f821a33f40258401009d043602583cd1b5e105c6e0810d007630ec0228cb902ce1ee40ff81451ad2344c66b43cd821a00ec61d804507990436025840b1b82106c20b8c3b1b5e1cb4755810c8e5b012c2058dc1082e36bc20d83cd1875102e1c7804b0a0a144c2058c3b08321284025840b187610646d7808b1ad21cb40aa8cb88e5b05a40b282db023d102e0d0804b02d205ac2058d9d075a0ffc0128daf00de17d60a68cd68b9316e489e440b809601d42f2838f079237121c7c04b081e30ec2058daf071e0f360a98cb8871f0e3c67e80490096103c61d840b1b5e05a40b28157023e0b546b4438f8096103c61d840d009f07dc6e0404b98aa013c0258dc0809f07fc0fe8d690732352a025c04f1b0a012c0048f7901aa0d646a5824703de1eb467e404f8096303c6a5804f00c601b461d8cd703fa07bc0fc8dc119fa30bc6b4404f981e013c6a58d2303c630ea027cd23181e352c027804b06b214341a7851300be01940308c57192a09ec6ce8cd71b5e133c12884b1167104360ab8d68809f013c61d83f307ce0fc46e08d9d1b5e04340258019001230fc69181dd19f904362d7838e809f012c0328d9d07c61722025c5f51b821d2c6c2804b07de1722025c3cd18ee17d46e0804b0e9636144278857192a02342ce80310746141428b844706b205943ff8c3b01d2265c4b68855049201140d78cb9136a043484c804f0e591ffe427874b0ffd215e0b5816701ce09b469181eb03be30ec01d8cfc909f0f3402585f51b8205ac0b3884f01ce09b469181eb117d213e3a58d85079a31dc2fa8dc106b205a40b58c9510ae0f941f98d9d18760eb42288025185609244274857879a31dc0b4816b10ae03a445fc0831875213e64a81a31a460d640b2834f1ba20a1412d884f10ee029c45f474b8bea37040b58169193633f41d5874b004a068c0ef8d228e9705ac0b48c9b19fa17d46e0803d03ee30ea1e6c5f51b82314c2fa8dc1079a36741d6816902d630fc0128d230342077c67e43cd8bea37040b2816b079a31ac060823d19fa07dc3a54c6b82ca059c01b803f187632e40a98a19943236ba629c037008230ec0fb8cfc879b17d46e08a05088236141f28a050882361421785f51b821d2c2ce85c300560f341db4a0586b205940b580c3018e010412243cd80a61eac3d983cc8beb31ac2fa874ba15630ea2facc6b0bea348c0f181dd1a9633f4020823d23f517d66358f7906b20d3c28285130bae074c3a583ad1faa30fc34a803f140a17d23a5c5d718a6352c0f7874b19f931ae06a804a98ab022461d4c538a2e1434850907d08c5313e34a8404987f05a40b581a300e20092064c03f019130be7558145197130ae0b4816b18e5303e1cf8dd8940b16ac254499b8a8a06123dccd2303d637023dbc52706d61bda399c071227515962b289728d031a0468581fd1a3d1a060f181eb1a8d035e0fc8d0e80d701440048c2301ae303c034873306b21edc399805101ae303c035806900ce16a460f8c2306b20d3c8878c3f04fa094c3dc85d30d011cce02880d7181e308c3998c368f73305c60f8c2f0a1a0d3c1aa8513188e0c9c26b84b505ee2cba399c06903ca307a06bcc2300a2035c6178071183e1ccc0f28c368e67308c02880d7185e01c40378359140a305c00487b90b521ccc4cd8242940b307c0f08c2693370e3c7558c330292304a3dccc2300a2035c617807106b200243dbc2470e671eb48fb43d1985630da1e5c16502ce065a06bcd2700a21ccc60f806d182e12c426c850d0a260f242678c0b1846048c1ac80d7049a095461f83cb048e30ec110899a87970144611867d0bba17fc333806d182e00641aa851323060524609910f186e07c460d85b51baa40bc36686aa81af01443998c1f00da305c25884d90a1a144c1e484cf181602340668123009a0d641a787b9039207341408a050cfa035c83387b707a20f2c2e183e11ff230da502c4b11816308c1ac8167048e30ec1108aef024a29e23dcc05100da305c25884d90a1a144c1e484cf024626a2399c4d91846014400485050a2606fc8fb81e503c230dc61385af1d5606ec16b84a48247048c39987b901d603b460547b98e6601443dc8c0b189e019c62a816502ce053450c8c6e8f731ccc0918051009a05940b380ef181e01ac0348067185e307c60b85cf032e15b461984b118a61ee43c1828f140a071c17b8c4698a7307c2e783d0940b1ccc60f812300a200241ac91f703ca30dc2d787ad0ba61a04123473382460144030806500be281462b873318d603ac6454a0598aa03ac64147338246014402f8c5302ca059c0cb834f096231ec091805100be314c0318009140a1ccc640c14919491cce02880090a1a2814091805f18a601842898065099e0d3c1ac806304f61ccc0a48c8098a7)) (q (ReplayFast.packedGroup 6 0x14c40bd4d2f8fea1ecc84a4d2780360502691c0cd0242444a68fc05f067d346e0e08f089a2f018c0e74d138416013c7d182429a1f025410b4d0b848a341e165835e9a03155c1c6871899fb046c0bd4cf98a6a02fc0bd82d5049533de3668594995b185c6564cf3841e0662675c5430309339e3ac86a299c702fc1234cdb81a2215a66bc38506bd334e02090d4999304ac2a18182998f046c05f817a998718448d14cc18a4e423265cc7d50a4e3ec48464cb58dda180c1af4cad815608b2654c17705b9329614e81b104160912651c0ab23ad326e1e984d28c9f193c329859499330dd48a04c958dca4032629c53118a5324e1bb91888f0316fc3c04c8f8a8647aa645c53323a507562d681d4990f0d8c8b145fb807e17ea642c067217d11ee1d4847a88470e9c21147a3874e1e8a61fc36718b530ce2a28c3e918f0dcc619481d86d6231a01ac0351039320e2dc91e899030da48c74c7b89823fb2192c05b064930ae2aa8c2a85ff16d417f410185a6040263bc049227131ce29b86fe98e301c47ce4c6f8092414a635c3791f1a3e242a28c3f03061b0c09084d098bf14742b04c5b8a4a479a62ac57108e9314e04285b50376311e08c817a987f0de43854c3b86d6149c3ac8f8f02e645cc3f44c338a824552617c5451f1a3e240c182ef0e151a8e29286a298570e24072818e983f0abc4b64c1b8a0605ea60bc53b0a42157a609cc7118de1462607c13721f913de7c4870d0e1213dc179879e9673061482d80f695f3150c0938182953f136c2b14a198a7e1b942b0900d0fb6190c7c6901b019a06124f1c4251f4e18d47dc824b0b6e012435e81ba9387157c4dad00b0e15265e2ab838d0e29261632a80ca92db09f4140809122e123268af82de918f149c0ba48bf8c5a091a42bc12502fd21560ba884f8eda20c437b47ff8a4a02a407a87530eaa3e343e1915b03091f9631a90128f731d1c0c246a3815205d2325c38b0cae1c4a19fc38d20390ba6174825c85ff010412081bc85fb0bfc19f82fc89f717f4325433b867a0cec27d410182021a8a3c0c59921dd1dee296842501a513160b4816b09891d2e37d872d8ad61caa346c62d01851a0600c90348beb18dc05e86388b67043c0b744c583420104012449b8b3a0eda1cdc3fb19b50c661fd806a81af3f3437b406b887e3fca027c04b0632035c027868107360214028807101ae013c1cd808500a21a04034806a87370e6c6a381f719cd0e6e0fe8c9880d7013c28b850d0736118a027c0d7009e01ac6118c37010a33ca1cdc0d70d0217741c79005073607f40f78cd319f216d40428051001206ec16a814519690e6e06b8cc71a8e07dc67385b5010a01440048c5b028a32a21c7c38f03fe07f469a438f9b66351a06bc8c915f2175c1c785a9010a014400481bb009e01ac06b82d71d56144c28284a481af0e6c06b8d0a8737078c0f38d34810b0104042438f809e0e3c2eb839b0822312a1cdc04f071e0e6c2eb8d07082316a4649439b8bae16a40f78410871f47dc68591ef19cd0c66025838f0b66126c18c84c509360c64027839b08390c662d4823f0d1a0c642c1863b08ca17e22d9c68d0b52168c02785b3182e307c62b8c330d1a16a4286834f06aa144c85784d1064e311c17b84b3174116ce02785f50b661074086c045021916ce62b868d0b5205a4286851302ce42bc2d98d01001204f426685d50be517d6346877b0b6710342fc4415809204321c7c38f0095100640386b0871f0e6402785b308020e3c20a4401984e100461b45b3809e315c08680450b66309c6098155186516ce2d98dab02ae35922d9c1ff195a054c6b04409881230dc60f81e9184d107620e8c1b183e076c61344c59a0e07746974413898a430a204c4090825107620e81f303ce338a20ecd0f03ba33aa20acd6503ee33aa1c7c1ff071d104e6b281eb1a1d102e6cc83e71b0110260ff81e71a3d10060fa81ff18350e3e61b81f319f102162da82410371013e89a804f00c20e3c0b4816721f2014409e840108123f7c2d9404f871e013c01c91350815013e2099061009e1054463404f871e013c39685a90a2e14341a783550a264304042831d00be0194267874b083a346c68b84b10f7232142d48359069e0d540b3827b1a1607b467181bb03720b8412086ad0246270c4c289a905de0954148878113c510763a5850d0a26133c1c78355069e0c741ac81e105d61f9413d85f5083a321c2588a9f13851f962d485170a1a1ee63f284628e97330c0f081db198e100466045f59a86078468d441d9a2e078469f404f871e10742fa804f0e5b332465681491ac117d6004803700a2126e2eb8318809f00ec0278cf7029e3302027c1db009e330a20ec009006e0144346841d0bf1104e1c7849b082516ce2d98d6519f2076c68f45b38b6607d40f48ce28b6733ac0ef8d0e8937126c2d98cc9195a052462b8d608b6700ec0fa8ca318ae055467b449b99a632d40a38d6488270e3c205c4131aca102c2008cf903b6438468f440b871e35942058d4703c2347a209c38f0826102c24d8d0b03d234d224dc1fb03ca343a205c0630815104e1c78401082607d40ef90e11a1d104e67581e921c2338a1c7c5170a1a0e3c1cc841300be018c03280611986331c0f28cd3221e118a209c399081742b402844098a1a144c044840308321332200c03b0219) (q (ReplayFast.packedGroup 6 0x2a2419781251d6a3acc0f2841b1d8139ee1478d47174e3a2473d82eb1d0949c6389924780c2483a901c1c11d2f0cbc77e4713a16e42b404081af05ba0d4c12146d3a406386a24ec3990542127436982ad0e260e7c92383210bc2074c0348063055a3a5c937c5f324d706c42d582de9d2f351c74b5247873e1c4c24e86d3055a01b480081d30b0e491c0cb8165248641ac1af823123fa40da92ecd771b9e07d4684506b9aee373c0ff8c4c8e2712741cf87130da60ab424e9247073e059c835813320024972835c167055a0c842f081d300d2063c285855106be08c48358fcca4bb01e47198e4b189a07d41af82311c1d488e2f0806903a51c4e4cb80cb1fbe124c19f46d3893a1ccc15081d1230646dc68b81cf2362175c036925d073e1c4c3698f7ba1a6488a369ce970da640cc0688ac921a6191455c86c71ef54976922849c9d2f37d474b81ff1d2512765a8925d055a12741508197063e1b0c93586e924db47bc67e526b97fe49a481984d5158549a61bb92251589497624e839f24ba2e9a933ce9324c638ca92ec32f24ce2a2403c925ca4cf0cbc0e08f0ea4c7017c9318080a4cb17cc41485d30e25498e00580e6a4c3106c2fc525ba4b2496c544807924bf0cbc92ec1251d92418c719525ba49e493292cc6d31661495e3219198a4ab20747bf80f0a49f0704369522396622d1c5aa8a890257150c1bc88c70256468a369cba515422eac366c375244912760b3924f055a0c7c18e813724020e7c0c4849d24aa488a24ec2ad22e60c7c37486d30d9a3eac1af823105ba0b7c35f849d0b29495692a835f04620b7c925907903d2079c7255255989a079c698524fa49e2d423afc36b0ebe3e5a929c2cf06bd49462108436a49f2e9c0e0839f249b0cbc787520180c24804040524b9e1e386c0f98ee6a4930c842f081d300d2444a923d0e1240306bc9005245839e46c40369112a48706bc08b82dca483190c38b522b817248aa91fc5d920ea1b6a91ecfd717f148ee714806318d331a4040481181ca09ea3adc75b1021458e0688d610c8a458c3ba52399f3643bc0b5804f0246009430480bd140948de0368fe0a46b019c8134f8b841609ec7da80cd0c863e2c4cd48c983622322919d183236e1c4a916c2ad1c3a34e4916831d0642018c88d522d855a059c099812d245948c6031908098d342b4634522f84163f5c395522da16e456a8f5d1eb1c65372e3758dcaa45705dc0598dd105b948a600980c2a44f039480d52258c8a35847c5cf8b235d488e03c8e32a44301e4714521f8a82324a90ec23319f9331e29a8cc6a0c7418c873521b853a082c7eb4ca58c4e32927ebc3891fad486605c8242a42f1dd4068879104b9485609282faa42703c4908c09d19fb14c467e520f80be444a906c545204140963979024a41701b486952098012073a903d1b71f92073c03684d2a40b01e470e52039c1e077c7254a07940e2ae4351877b156136ce7cb87e9021236ca900c03905b947fe5a98ac719b62ea28fec2af01fe0b728ded1bd175147ee1a982e2a3f31b5438c51f78f161dd28cdc645233547d653d8d6115b547ce0df8322a3e32d446b08ac4a3df0594654835e9faf19647eb51ed9cd603a474650b5a16a089a8f5cd171e1d47a604e80ab02f614d45ec51e78c5a092a302c2dd06be06a4103822689eb3e3406882f109ea061206dc35f067e181406d51d39f4a40428a0c4c91b56178413e46618716198413e85e11a01203e1c685572306203c68050138df60b9232ac655228118a63149012a37b07045a951a994ca1a8c5eb4c1f86960d4c60f51a79866468e7c58182a28b30cc8a28182a33f13fc2878446a31f06a41725189834e374232bc65701953fae8d78feb133537663328dd8a2e71bb4107835e85e3058c7c6878f05e21e7a6b0c5451ac113de27b825ea2e32b0c3f88a7aa27b1b8c3c48737195a0a9489e8bd4a2cf184c1048228a2c71e441325033a0662d3a8afc0bf1b89456e1af82dd22ab06bc81b51418aa61c5a89ec2dd0a6a06a48d4817aa27703d43a2878ca13f427c578501d81c2407289cc207048944d629386f6a21b0a943cf510386ea0612866c0e3219943be0b482af1f314356293836b216605ca7e3c0df1f8d430e36a8320a17f045c8e250bb865e070485cce8923623bf285ac1a905b933ae068837519d542ce7d887e8a1471e2c3b4509f9982291284bca450d462e5281ec1af2079423e82280090dc1036e06d8216a1071a74209507d8a623e92654c2371951419e03681d29f7b3ef430c50658222045c01250538d5a411a81ac353059e090a819c0d11585407606d8024901f075c4078069067d40660df8ffaa01b2fdc58a8cb914c93fe61a983591b393f361a982de9f8f03640124f9d875e47ca18dc31b05c12e765ce812715411aae15886aa8827104c8624e7785be0b8402281b89bbf184c5814ddd8a46149c5284dd98716340410580e518563f7c14246078856181a6ebcac319862ac26e8c2af0049372e7cc8fab05621652178c25d05e205fa427c3690a4e213c6604dc58a6a05ea6e0c08505c536ce35682e299ef1b4c67b4daf80820b8a6d5c27d1b0a0a026cecfab21460d7a6ccc0410f59361603490809b0307041478f089ad31ab43794d6585620d7a6b0c0d10309352e0e08ba69a8f2d440688ac49a8715f42bc86de9a7f) (ReplayFast.packedGroup 6 0x4441ce8dfe9fcb1b9c29b8c731fca3b9284bd0ad0e253f9616c82cd1fca05ea759d0e7241e0202389ce291e12077477744fd859608e213cce0503be3842088c1110dce1c4c1e58f9b04f10eee0908c2a84f30444389837d05360e8438e872504161b9c1dd81a705623acc84b8191227e09e42ee9081003201b4880818f199a13f48f78244a27f0df414d83a10dce43bc105901b1b56161c89f50978e260df414d811107421c9438e8eb30dce0eec15881a721de082c0cb8537234e425c2ee9081003247bc1228631199947be15881b105a2333438151a7835e4862759c20b04f60394759513f9f8e06bc1218245017a41bc80950978536082c1be901b1b56161c8664eb397fe35b67c58ac48777082c1af804f024618245028245017a06c41dd8d6d227e0e3a6b6cfb5105210221ddcd6d00c60eec8404d6d841635b47da471382221c4c713c71d0fad1c4e389839f1bff1f5c0884d17865e2e9a389c1111a2e059c1bf83a10e4a0db46ff82ad22e62d4475987131ef62ffc7138bf69ef717743334eb386da37fc156877d240204cc096816712823acc03c922c9bff0db45a88ba7248a480a68bc1110dce37fc1d08725032e0db40b28d17055a0d7c7bd87131ffe44fc8f74f7b97fe425c5624d1786da49641978b51249e3bf468b92729bff0dec0888197072e3b9431592591bfe0db40e08ac5065e3dec77e4dff96aa2cc46ff8a88a347154c38b87150cb633da8b1c6bb0c621bf289fc5d724dd42e600981cea12f15141bc82ad063e1df43618121234d3dee08881bf1f9207448c191b72362073c68b85d700da425c1b690b901a23dea84bc7250c561a626ffc36d06e22fdc5a881c122c5372e054817086db0a3c14c8b4e822304441be836c9b0b0dac3514c6983f207f40f18f0a986f190c8d7436d82220e041b648bf86d63e5a1b6c111072204441bd836d1f9206fc63481d1230646dc8d881cf1a2e175c036837b06fe30dc5988aa101a222fa61bd283117e03448698ac9157201e461b48bf851e42e21b6cd8518d204441bf837b06da0d345fe8dcb16622a845d5828f01a235843b887750eb21d5c45f8079242522fe522836b103a22fc84b46078c3a181c2ca48bf813a22fa6e5c111072e4934088839706fe0d2c0e08a89065e01e40928ec9240238ca6c2c11106fe0dec1cb925a98d30e540884c378d8e04a46ff4c23865e3c9a330d0e7189912761bc8545234646ba088c111093a198461181651b0a372c0e685d70536082c634816500f20a6c1058c369b970ccc84080190536082c6d580630cba372c0d88245221e01e491d8ff19c9607c47074d85873a1982611c1970322044414d849d0cc20ccc61185dd244d30de91d8c4d1c963e640f882cb1c1d308e0b3820b200a36148408dab031e00648808dcb0a1617fc68546618cc2044414d83a1093a068c0cb8165186e07240e58f9b0dd21cac6528941184530de08886610536127438983a104163e8c3958659203636ac03485d7158a2e9c197812500f237f493690ef0275308e91c86eb0dda16521c7c38f186e308c0fd8c269f47199426485e11b55372e6e5902e8cc3044414d83a1093a48bc0b3820b0dd219847cd913f1b0a01b419f449d82220a6c24e8ff124d60444105827b01c6065c0b2820b18d23e8a935c39d1fe3044414d83a11fe23ed2880c009002606c412282430c66030a7f8c6650cb21caa7c5c3791f153e8e03c8ff1189a3e8a408ce1b1c520794725477d855a0c7224ec1110536082c4084111893a04443be8ea18666345c5a8839d24d5347e0308d1e9b670dac6d9477d82221274199839d0efa3a8403c910116622a8414780d1248f38a402f8e8ca20301e45a88d47051e0704947805f1d093a861ce8ea09fe3386c70781d91c513bfe03c9247251d3a8692392868efb1274088839d06664a245d38219057601e45a8828f03824a3c76e90b70112020475083e1004e00f477f85a7035a1df47f8910090ab0dac2938854a51f0a3c0e08e10a51b05246fc528b90621be2944c1af01024a1e9358b50847308e41af526b851e48828f6d1ed1c511a363468242a2b73e244634e9783820a3c74b4e7ba03a444a088ce7b093a0e848ad871324e60ab408885d724d64a02088d15b093a39ec0888b50a4db492461481fb18710446389811100d20a3c8f7cd4724d904460cb871324e60ab492181650e66074c2c385dd051e49248f7835f1ffe40dc088817b250b13f42808462a4e706fc0e881cf2362175c036927316624a0e5448079065e04946fe5273851e42e4068927315414a0634985f2a4db37bc9368e88a493309469c81ff1a91456e73d9245055a492473d9245055a059c399806d030e062409681d30b0e177493a915b06be047481b527f884a118a93ec35f24eb1454231471380c61c4a713c0790c8a389a85ccdef217249b60ff8e8aa2ab018409d4e7b96a239ec156831d240212748aa8197051e49b493a8d38a4db0ab493652759a1a079c6125155855a0c740b38187025a04cc900828f055a455470e8d391dfa3a240ee80e906be3ba411b8e60a2ab0ab4759c94100f2384461281db06be45547024e7b893a39ec759828f16a13ace7599274a4f73a244118eb4a4f3174c38c5277a04e41141235275966249ce03c832f1c393ace9018ba69cf7127493880890e26018402f8e7b1662))))) (q (q (q (ReplayFast.packedGroup 6 0x64427742f189de064485a82f09cfb39f40dc50b5855a13bc80cc1111d23181467e4e8f8a8a0de4747460582ee01de73e807705b908ae8c6905704550bc65fe8263073e3a4494584ef02221b8c5a88b1506d233f408d809d041249e4277816517fe351c8f88ac5174e0bc43b8816325221e1c39b8d390c093a461cb82629d1f3e347c491449cfb0b742dc82e099af1b0c26b4cb586ae1232640c2a5208d308e037814095130a9467e878f813a05dc85a477d855a335a384c7771ac1098e3eb82628df303445ff92a9232a358227bcf8d191d132e16f835f0352081c1144263822247d4131838105e70a8c1d04263a3ea13bc0c881112506098c5a98ac718022fe4145820924f203441794263822213bc0c891f52506098c1b48b51051608242658ac31592191437c84f70f0e1df227bd2790dc63e243c784f70e12097c92c86c320311be6322820906d21b8c1a5837b05be2a840d484f70f0e459a265c4ef032247d40888c2284c72ff4277819123ea098c1c083a1050e4a8c1b48b510df22b0c30984ca8efb48448b844cba4ae132c56146f984120da41c083a1050e1ab40689241104e4a641c083a1050e08241ba816306d21be43b8811b22791be61ba8cdb19d62e948118be484c747d4277819102224a0c1318a89158e2b0c564828b06d2184c32284cb9ad220b43a1867484c70444277819123ea4a0c35690bb0516082493c80d1218e098c6008bf905e7466c6b0426381a249e4088928304120a2c35684ef02ca098c15682f30ee21dd47c7879104ba06fc18f86c3099613545fd44cb86d21ab494c42f386d20344104828b1ac206140bf8bfb09d60484309877d0df206fc8dc882684c74a0c1b486e301a249e4104828b02c6485c92c87710eea049417487370f220a9412e82f304c616c465a863884c70a2c104927904c6190c3568c811d92208c73e8e911d1e04fc309854d099649fc5ea50c781a2064493c820905160dec90b87750f22098c8638c010c8a2fe2863c19124f20dec90b80d104120a2c0b186e306d2496409282e9072a49ea85dcb5316aa2d3c1b4854506f2184c37988271f1a3e24906818318662cc409086c3218d308e91782a307420dec85d8c23166142ee06890bb24b14a0e94b8adaa3eb4a748fa47778eee0d228fad1f525064aec2778191151204449588079055a4a8295dc4ef032247d495192832516058c08892b1054a0ab45a8820924f2485c8de87710dc60da439b52b185be16d473b528ba5164a8a941c4ef03224a0c56252a1a5622a82941cb5101a213bc0c8927925464a2c95092830eea1d5c955c07901ed4a0e068817f242e048415680790efa4a0c19085e103a6018c6fa52a196a20344277819124f24a8c10491f502224a2c1a5837b05be39dc90b85af0eea1e441318643072a1a62115c0ab0c2e08aa94fc7730ec20562945c28b16a1485e6b08cdb175547d62779211253a4a2c143811109de2d44356819123ea485c1048c8108d24a7a8c7c0d124f2463a90bd279158e485c600529fa4f22f6c55892179ac247fe0689124a37b2b1c8ff91bd242d47d693c8a7b1632034489291f4a51713bc5a8819125260e841bd8bfd02222c541b48ac5022249e458a8209051603448c7d29f0ea603d2277c4ef14c919561d0837f032d13be0b086552556044495d8b51252a4af438e92a306ce029c104918f25160a9415692a10f3e1b942778bfb211a1da43c591910c121854381853317b54b0e29280a910114b06373877aa57f0e7c73352bd8fae195295dc65525731c943eb510d837e0c7a27bc3770f1e13da32aca6517fa04445a88655252a4aac95180a704124434156928aa56f0e7c75152b580ce04ea32ac65517f9463e1b387630f0e05bc8c78226a5170d9c16f82e103520424945465596a2058495586e306d64a8c053828b041233043b187690f16089c0d482df054a0d2c156879f25421c7c32a52b3814e0824113510d8412029c1b38111252a05843718cc10ec61da43c582270fe206a45d282df06de4432945d28b02dd19560b086e306d64acc053820919821d8c3b4878b044e06a416f82a50f3e195495052b382222bc403c92b1865e07048f5518f8212463a957c32f255b01e40ac52ab8d7a4a92954cbff17ee0ddc32282628c0b0a9430252a5a54a2992640c3691902415c65652a78aa204dc0c752a5a5461ab48598bfca547044458a52918dca4a42950c36f06ee2eaa920c3751f1a1e3c0c282630a72490294fcf8d09ea35845d550c7855a431a94ec3810ca94a6e2f086daa533184c3795297963229ec3668b12a52b0a4c1458b12a16742cc660529387021c7c1d0529185d23582945d0a3044d0ba63b887750e6e1e44174528983ea3c0a943c76d25154a0e156877d24460c8293cc37506ee2b22939c381249d49be58b80a714cd49ae7098e0303ea385a92dc5110a06128a927c71f0ca9493605387690f1608aa91dc76306ee3e346b0523984121e2c113522f851e0a5456d522d8aae3e92914c5d124f148661d883ab095146fe3e18757086e03d421091be90130a4c1bb8645101145fe7bf80f89dbb42b401b922884f309e4776917f1c4909e613c81eb03ee3b72907c05f00c609ea901c5551f4948061a982d1048947be37389970196155c2ec91d2a2bb03a470e513f848205ea880c7250c5637fe8ae83a08223) (ReplayFast.packedGroup 6 0x1a5c7eb411788c60f4c23a4111822220b4099411184c604cc92b81330222088c08b44f185c2011416f4223855a086e35e92b12431045e92c839f0266098c1be86e707963eac90b81111b8a345c69b8d3309e214dc0c8913d0d6a1c0c95882a506a60ac415786bb02f63984167811701563ba4111821b0eee18bc893477795622e545ed83710eee483235dc177010a0b9235ac1110266496468b9217073e13c40c8913d0a6e3714131837d0dce0f2c7d586b50d761bec81981770c0a4adc1a982af21761e3c893d279050235a400c865ca17737140a1925f1c3a04ec893503382f633bc8b844f18266496468b8111242e37141cf826306fa065c94190331cc213c429990bb0e054a0e35e8132a4f32504866525f8026002406252598fae04ca92bc71d1f95491e00f8011018148ce2a283790305486635e852f0e0530be1bc8c2e93370de44cd5217a57204ca909c52d088e143c2544aa19cfa00ec16e413397fa2a84131813302220a7c0c8900ca3eb07a470d426982ce1ba413480ca95432a84156819702220ccc7484bd58c2e2f528f8c55701ca30ac33284c9237b49fc2328804a187084405a8cf4954304cc0888399073e430c68b91f1032201e455050c384c604cc14f91bd0322430a8dec07902660e641cf8263053e2fdc08891bd0c26345c7198f510112119431e4aa19c662a840448e6d08ca13c28f8cba900f2497c56351bd822229ec92f8af09b0316bc2d582e4826704cc1998d80a37316c431f519b813a03e28a2c0e5216936060998263073a3f2c6c04ea18252049455c4daf8c86033413f4d8180f204446c08191162a3a846d750b58cb209fa82dd05b02fd36be5ff8ba7158a483409287750ee61d5c3b092af0212451407c458b8b16160c36f4d8182660e441318197216a04cc1c8839d1d42098c08892a51b0232047354d819b0200fc6d7514189c611f482bc3bd1f9d06ce0d982e4a08f178436f501980da09fa13ac70f04e920960d281a304f91bce1568e90826704cc37982ad20311bce5fe826306fa0e84412872b0cca1bcc131837d026605941d088250e561ba47d5853119fa046c8238eff2432307a379c26306fa0e84412872b0cca098c1be83a1104a1cac379835322811fc621580d28de74a8c356826306fa04cc0b283a1104a1cac374835f040e33f404e8bf706d20a5c30987f120ae1bca8c7c54f0e3145c67908ee9044a398289eca7b15e204946e28079210920961318133104a19640c88111162a098c1be913d06a60a0413e80691fba0a5468b8eb5174e0494562513d83224a4c131837d05c204240888b1506d2098c68b8bff174e44f4562482584c619640998111162a098c1be882506a60b4c1689145050209f40348dab052a345c2eb8e611dd23c7c856916783ee3872412c13302222c54131837d0742059414a8d171a720d7c103882517ae1e3c73e817719de398477482250d1e3c8273ece7d05b9451604e80ab02f614d45eb513d80f2049417a875d02b142ce2da863895872e945fd82f51585421670e90631d6904ce0998bfc986f1bb4842427584ea0c7a099d0c304c61964859826306fa065c1568111186e1ab417082df1cee0684022857f026530de61b92a2a24f051475a50c79542387232ec65d0cc61652861c111201942ee85a92b0a1672ff4951826306fa3a8408890b3206642ec53250bf88fa138c29683bd094142ee0538d171cc142ce3568c37a166299217acf89186e1b941b881631f1a3e244cd82f5019a1e7c10382808267039461591d9025b04cc0968024a16b0d4c824c0e5185635a4036827a85eb0dcc2a28c3305ea060a819ceff1b0135963758d649dff00fc02082e49d43044472fc2951629371614a8299162535a66b482809b0341440608013042247646b4c27b1a3717748404c81962a029c53244f189e2286c0548b02812b02548934aa1a15a00dc00980c08eb703e43ad86749513033495344ef8a6e059477291ef0bfe032a131c4ef04c620b61ce87d689e3029c82444ef89de0644278478f8a6a42fa37cd0b7215a05ea2bdc465011113c6277826302220ccc1c8839d0af648cc5a884f104120444131922f073a0e4419986f91542034403c92410ea6484a37cc26307220e741999233073a0e646c044f1873a0e6419984f08af7044413184ef245e0e741cc8333162a2d44104927900f246f41b48ea11b022a84068918f104a38a4923809d17ae42dc6e244f58eb24232278cd8115e113be131819702220ccc1cc839d245e13bc1bf8b5114ca2e9c92280a700f2070477f8e5f215a3842277d22f06fe2b6c57892451a3513ae23e84a9094a138c84e42f189061462131d0b516a2044417882630e4a1c7494b8209252a49e437c8ac489971dcc3b0815a85e32ff4277819105e20e0408890bb16a24a5437492a304120da427a8613099613ac1b78aa1055a35a2275c3690dc633f404e91710f1620b437b86f309e21ab4640857a8997184c1b482090dc605940b180d106ea132c413882d0f3e1e2c54444cb82c60da437186f70de613ac35681850ee21e2439b82a5099513d61b48b5104121b8c08890bb252a0bc42778ac32066058c1ba84f50f0e33f408d878f227a0ab43b88cdb174913d61ba81631f1a13d43cf8ceb02fe2e941528be50242430a6b4ccfd208e1e3c82b8d68a177098c38f82f0a16b)) (q (ReplayFast.packedGroup 6 0x59c7d5871d23df3f0c31091eea3f3059c3bd51a98c12092a8a9c36f22a5466e1ce8e28a3230d8c087915da506321a350c5530b2a33dc32f87188917109429685190d42122c36085b1088d33261b58cc88d531aa424182b8a27b18d469b8fa684cb0a6c1be8264858f0a9c16350c7979602a452d50bb8dd60adc1af50a380360034061509f9f1a3e2417a502d8c561c94806c52f1f853fae14980f49f2f0d946614f4186fe3a8e19a83a09cc30e747914a8986c62fdc5eb91a901521d8c3b48f890eae487c07a8a8917cd397e0b386e70aaa14cc21285191f4a3e9c31a848109163ee405e80b7025a39ea6fdc5790ccd1d7e094875e850b3e347c4899b235e03341424c8b87560ebc9238c8a850b190c1424c5b873a3982561c6091f85298e1c391f8947317542ca471b8e36261250dcf891925220e8c890a318b51e863cc87a08ed71dac0b74881865a043c0b787670f320b24356852f0dfd09d61a9827490730dc43cd8f8d05f205fc0df80cd04f5025613b8094906f1e6c3cf820718560394090827b037e0be23afc3730d8e20e446346578e3e26121ddc71f0cad04ce1038fd681bf044406f81331706299c58b926f06c6043c0b781ad8ed21d5c8eb4133835a04cc14f839f01be044484f8331249a286c531861322ba465c7a8413381be04441dd813300f2286c198829503564962099c13306f60e8406f83bb0222375c72f900c8777044451c8ae3052a375c86340df832e059c0d6813306f60444105829b0742037c5c1833107760a6456143bb841648f206fc13306f606b414d820b032e04441dd82991bf61d7c440888300f20cc470e80df1d46090c2da88369d47082c85680e51e81037e1058fa901be3a8a3afc3650536149c419875f21761bda3afc75500f21d7a7a0c1c904f537ee14c820b02ce044451c852706d620cc03c87550ebe1bdc4178f851b0a3e5c40e8b6d013a3ea41218633037600ec6128e1d06be051c6fd818716ff0c4413d475f853218248cd8fa887772dfc90d8a6306620eec3af4ea384f607248564b7f8536082c0888fd716fd037e06f820b02ce3ea412290ad008230a47e382b306bd347e1058fa9048a330602088f98b5e06ea47bce6b0c823bba41bc03b03751de638f8fca8b673e347c48e8f06a60bd2132c20b106620dc3b882f4835b04cc1bd85b319820e7c0cb81ad14ce04445c1810f066201e47198ea700723aca0d6ca65022206b46eb8b8100f2043c7198d1f0ef106b613281111d4606b403c810f0ebe048488980e10ef338cc85b8ea68ebf01e42d3c10f0ebd06b6151821911ee23e45bf8b8500f219147198f5320823c3c75981c3004e00dc01d8039007a39b47798ea71e82027c2d38779035909960888b2906624a52130c26506820982660ca65205a3a5a3c6c5af049516ce0888feb050e0a846608b8316a6299c58b926f06c644f43c68f850b6533067f582a1073e29940888cc106624a42660c36b050e04445948ae3198208243b4878b195a11a45b64feb9fd648bc08892451472286c950c1ab00f20cc492cce1d22663ba2922cfeb245e04449228ea3201a431e57180a700f2431a922cfeb245e3a8c79350c7a18e398289ec1ab25653fae7518feb14560a3c03c8e1d209311b40444feb9fd640b6099837b07423a8c5a8828f201b04449224feb82660dec751811114722ca4147819700f2387475980370076398412580a924b13a8e0888dd786622e0269ad2871d452e962938c8690670dac29387591f1e20ca099c13317f92b0e69c835f14ce04445c180791a6904ce0998ba6948b0df456142f586f23faa099cba5073e29141be81111d2e0cac17a81331bae298c14c9049143606ac3098ee9232e3c826ebcba5148a0e7c74b82f502660cac1be9049073e04446e292448267299438f82f5054e149c5ff837302661d8c643413382c20d94371879f040e04ca69ac10f1c3a40b495b42f594ca4a8c80692a306560d941be913d05ea2b0e10592a085eb3e3456182991a6a34e417a8ac9140e2fac3bd8bdb199336147d88cc2940f0dc466442f59f120bd44638a0715721db43bd88311bad4a8e1be871f14ca4a945ff92a30ec6330458a52a5a27a2ffc951c36505ea2b12824c20b20914a867d186651f6944f61b585270ec6209c4194e9782222e02419c81d10661bda522cba5073e044489e8e9716c62cc4522828f248b01e49504e97974a0e7c1cb8197248a3a5a950c10f1c3a4a1c95b4e979d2e2d4294cc20b24f30e248244ba5a4f204441be83a105362e945c18ba9162e49bc19581ab252f39b43208ef2974b49e41be83a105360a1c90b8ba5213e0444926807922ba44cc719524d82224a4284fc111252d2e9694c811116c629145d28af1213e184c0d5924ca5330444195929794722b8c65c8b7ea26f012489b52838ece1e641625279974e044489e928324f24a52816c03920594a56515929180f2043c945ce331d4e4a1e85b8039002a047a941c111165249e60e0807923d549663168b6ca42f0a7c1be83a0a2bb286c0d58ef2a27b0444197833116c5449e1be829b074142ee4178f85190d40ce006801501013f66293836b250e207269bc247048a34ce02090de9a2f007400780c2905b07c40f78e308eef0ec41d584a08d77010401f82dc8d6b2e9c5ff86c717cd098e730915d1d11088e1c48fd88267) (q (ReplayFast.packedGroup 6 0xe7438f846908da115c3478693089a15640cb921920a203340b2853119fa1bcc04e86e10d760d5c24380d3250e13dc71791c6a0a3419467e910493cf1aec82844f789ee147c4c689e7139204ac4fd44f789ee262a73ec353055a36aa157c00d055e045473e4f01873e1a4c0c3818b01c203941ce8f0118d14b1e26f89d4a1ff120487f526d80fe05723bec1670ef93d9693681f903fa359a708c3b10b22161c36d84cc98d331a47084f5b81ba082c7d482450082030a7aacf551eb60f9c7b252c5834a091295ecf551c6e38fe1f28e3e9eab0fb41f98f54a0cb3bfc3704107a0ca4624083504b8c12013a7a3ca55231a29b2780d1b1223602ba4bcd04b12f138be71781f903f63912717ce2f03fa3d1a770c5ab0b5e0b7a709cc3b1319270e29e89c29a773bac78081dd1c4531a66348d3b03ca07ec7094d3b98d2385c0f08e308afb15f469d4e15a3120b8416f81a120c938267708e1503b23822770c1ef03c63b8227bc53f1e76157c1bc83710fb613dc5d152b7a56e25e295dcff305c94ade4b18c3f13054ace28082daa1ff0abc87f4f778b6a3dda958cfdf04fd410e16b84a8940f092c122904306a61aea4d4c9a7140e26a216dcff305b54abe35d80c2a5531afc16f52978a3e148428e8a56a523147c28e89e0a50f136c26f8bbaa4d731dc16dc4a305b61282005c00b0012039a243c491090d49963ac8174a48b1d6461f476f8ede060a117c53f045e060a915ccf70e31488601d90d8a20f1ba415691069dc73b8c915922103be07dc935522b9dc607fc0f4926aa443381c0f58ede9dc73b8c91081db03e649aa910cf0b03ba38c2771cef11dc6079c7054e11a4423bf478181ff1c2148869108e2503d23872910c1eb03ce3c7a8fdc5af0b56410c1258245007e47ea90fc51f0a3a2ada90ac0b302ca3eac8d48237245547ae23e80d30892133a8d4c1651ba33eac6e8835ea2931f1c2b0513586ea3cea886c8a91136463445c504ba31a2632083c17b004a13fc0834fff8a1e118a7d7c7c70ac50fde26f807b07ed3ace4fb89df231a2682693c0131a4d095e1ba816304ad220e0568615110513be0b384ef031d2a9e03f8aa695871414561804e9d4b14bc80f86fe9d43072c331827e9d2f20a42e8904a9baf0dac3ac8f8f103a44d404e91a89a8f324c7d78cc284af3e343cd879f02fe095c17c4cdb9f5e1bda3adc6ad24890db64f580db8222036a180c35f060209ea06dc75b07023f2c1b685530e2a1b0c06d8cda86db036c3ad8fcb2046351c1b68ac500f22d445f383750a862ce25cecea11739336e5c08ac516a22e9c1ba921519b537161b892149adb16e436048119ffe0c4a151d22f05461652277c26906bd122e00a92b484ef0e340b286e91f5613ba134c31504d1036e0c880da81bf437c0dd85b50df9036e0cb80df01b6487c3ad40df832e037c3ad8381074204444cb8f41061a0c3c19f80e104ee448c24585af24c9122e03c80df102109de3ad80cb132e0e040b380df02223d041d0827706da0c34389875b132e0e0406d816701be04447a083a1019609dc1b6807509163a5a06fc39901bd005600d801501cd037e06f81968fff0dd406887fe85471a0400f80e681bf1d6c06d921f01bd09c62a984512029036e06d819684d3040c6ab40db8eb6044406d8f410eb63f2c15140db8196265c0b3838104d20e8413b80da84d3155c0658997054609c41348315031d355e35382b884ef1ba4182830f06be09dc19f40db8dd20c1418780da988f14bc2504839824a20e23adcbff0eb63a5a544c5310172311a47bc0a922fe1a8a3adc8f71ada1b9c5fb81111512059429b8c731dca18246ab820b06fa0a6c1af8d610742027419a83011f6a01e432182990eb5355e47b8d6d17ee3a945444d4b85324882544c7e50dce044414c8a8904160df414d8d570742065c1af929106692a260cb829902220dfc6a58a890669352e1bf81111bae0a6403c8b511512352c8f54a8994ca2a245a84d6d97ee23dc6e281651d660df414d819107420a640888335041635641af83011ad93d460368fdc98a7314c1214eb39b8a2fdc752c191221937160cb88f701be2fdc14c811100f2122e2aa83991ab20dfc0b38ea51c523acc01b803b04963bbc1618f3f091645226b0c17b1baa090a640c0d1167131be1bb8d608b670e0c2d94bd5a29e465c3208c6f228e484a47bce9719022c546e2811111ee4a9c5ea81ab07323bba5eac11111ee4a9c0d5929691ef37140888bd5035623dc04e80ab1ea22f5a5eac1110356375c5ea4ea5873238a49438ea499032c546e28111035632049538eef07324a5e6eb8ef2990306ac6e2811101be320447b51e986623bca7a8c53502f60e648a38eee91ef0e6447b4bd5a52e3bcc7a8809d228e47a40bd853517a93d467a891971de54a9e8a791970df94a7e94f8182a54b19040da803b1bd14a8e22284a6a52b096c7845291860630aa941c425091a111a41bc389106d31ae2a68c6aa4df05943bd5269826e30aa92cc53101a51a962ef86a4a42b1dcc3ce9214a49b08241b08736a48f18b46715215854e0cb490a524582120b22886d26916a1045e2a681169bbf1dc43ba87370f220a94886825c97ab2f543088dde97ab2f54589523d8b6a18da917c01d002e039a8f7c38d0dd2059c7d591eea43f14bc90f42fb865a0bea90fc3810dd2) (ReplayFast.packedGroup 6 0x3ee2dc83b30a0614443d4857907be114422985b90b6a16741d983ad06b6145428583510a0606840438c35187a31146088c41097e12f433585bf0bfa30640c78c4900aa1a743e7809b088e03ec2378197020e06d415082468f9f15e42298087097e0d44285818f0b721f3c23785030a22281c0cb47cf8dce1ba42b6872b189903ee60883a306b61454606809b006210c40468025123a03ec3e7407fa60a01fc61c83e120d14c160d085af14714c0e3428da8a5c74b8c6b34e3f8dda1bac1d68e3e8003183400087b09e8f125c7a3530189824bfe37586e90bc21b62726c6eb0dd2393297ec3e5218939362ef84bd0db1233e024835b119d35b637586e705ae35b2467ce4d119e091a897c5bb25fa44bc63a52fd86b6027418c8246a5f7054c65b52f98dce1ba496a52f787ce36a297ac693189928e637686eb075a28e211fc691047d4bce2ce83f3210d4bc60ab815119654bbe0aa8c14a5db055c68e52eb82a232ea974c431076d349668a8d190632349211fc6ed0dce08fa973c6ed0dce19a43358c3d047f08fc85952e588a23102971c14b19a94b861f683f31af54b7e0a58c38a5bb36b41f68c3487cf36541f38c4ca5b71b9c374872ca5b34b6461a8d9707ce35fa96cd2d9185a0fac6bd52d987c60fc4618405d9abe017468852d78dda1bac0d083ab0b76165296ac5710e554b4e6cd8d8307ce30e282cc59d0b36362a031c06320b14b463e4876d187d27ce30880d693bb4b444f9861713b94b4630a861313c14b3e16a8640a59b31c422480d296ff0d4c5bf52cb8c8a3252962c0d125894b261b4861301ad4b1629f851f0f714aee29f80d6a4570e0c91544cb824a408419684ca9037109440d52b3883242aa699c2d71a6536666cc92b31c85492e92581e703b6383a959cf5907e23d9a6cccd991c8e0f9c7ae4d9987c60fac71e4819847a36623f1c045094d173e2e788188d3710c4018869b0fc512ae03184aaa01714fc2b0900b186549f60d583311dd126d629e89b4a49304941b8822e9f271c9c37f44e18a5213847c95009a3c618dc37690088ebf0a9c3af4c1f8562197460f52158cea1d0c3f052078a4225ca900c55907961dea314c7250c5147f680585628333187c0cc51e18c5e1ae438151c18e3a408a800c069200143f691190fc9e530ddc4e14deb9bd60fcc1f68f289837059416a8c1b1a0d281e0bb84a889fb059427e8503140d372e2928dca8e971a3c3a54ddd8a3e37728c0c36323c144fe1ac804f0c12091a50cc379143125b6412896ca17715148e040d78a3e035a704c169217534ee7048d3aa207047416e48c98b56232244fc377113d39de29e91810abd12fe25f8e76a153136c586506586d21bd27ffc51f0a42224a7ebc53d0a7e14ec5604215873e1a1410a4f8783720b927a3c49505c13cae0689134995314f429f898e98473ec48c649a98eb230ec40e83531f0d181e4d4897a89ef034488142db964636145104215842a15641cb81970796308c1ce869309ee11a4236868f09d233f4298847d0236153416d8f9d0d7e1adc795903d0c0e48041ec8ca924f93cae03b925f06a60ab414081cf18d13ace2a684ce9d43141c7ff4e7780de0f7a3b7c76f0ac138fe2f185949c5f1f742b04c23873a08542ac839f032e14c408d8cfd08da11a43498e2f08fa4a1c6114e2f894a128c35f8043078d387e26f8bc8939f137c26d89ce9be73f7c26642158d0a08526f5cf2b07ce3cc2697cd2f0f01308e7178f331c4607fc78e46078b2a083c3034a0785aa44fa10ac4f7042a15642368c23054215541ce84691f3a37ac231842d0d1e40f41bf91130322281c27481af23bd37ae1bf9113097e13a2611c46d09ee1554234821505420e740c8868f140e308c231850f2565308e27b846d042a0a841ce86932036308a6e8cf55196b38dc71f8e44842b1a1427b855508d23e7410a84d908da059c2ac872506fe0e741cf911303220484274847d097e118c2808515085a1a4c7d591df0ac604743ee87df0eb23e3c3b082db092a031c65a8eb3252e3d1c57e807d1ba207ec0ae4dd19be603ac6f54cb59d664a5c7a38afd00fa1aae7128e1f07ca388216dd2bb0951085634284f70aaa11b41bf9113073e0e740b38f9d08d21a4c10a84630a1e140428a842b085a0b6c7d591fd0d561afc35b85951d4232d425182dd078e0d4c00482810282481c6344cb59f560474169802506be01b413f82168d57143c28082db1cee3f3408e82811ba231a210ac4f708da15541bf839d08d21a4c7ce8191073e085435f86b70d560f646118fd706b63fe2611d0a918d11aae6388c68842b11242aa8167042a3fcc1728cb505bd0856889806f100a031c2aa8f9d02ce08542bc83df20ca31a210ac4a7022a04740378805184611f41ec84a10d56140c7d580250b2a08548d54e778a1e14042524c23855e39dc1568c22a293452441d49b5936a15828c0d1810fb543f67ef90fd236d3d1e8468f469ba3444c03685551f3a059c85484630a2a10ac21682171ba142a67e48c0f18e141962aa8c0f0e9e414685484629d433a8410b877c8037006c00680c4a07b06849624f01848a40f412346e18a6e1c0a27bc39d09ee11a434b84570d1e1a4c37080e31f523d6c502853106fa3c047b2cf6524913c0605c8fa524291b8627b8697073a1a4c3478f0124ee01a463444f79e02)))) (q (q (ReplayFast.packedGroup 6 0x260420f45758d0a373a07dc0fb0aea000a2e0d0710f6915d601485c10d2e15d22e0cd671a923d940f084051a4115d60148dce81f715dc00180290b3a19a42e580050b8207a40ff85ed0fea1ecc192857501f63d922e0cd770d2e34e47b281e50832018c6884575804e15d22bbcd5d1b2a00a46c180030d2e07ec69e4575880a3312001d2f9000509be2818511011612820e9c6ed0dd209bc7bd4059987a08fc61240278076106481440038006172c01480051b9e36fc6f08d950b3a074c6ed80271ab219c42f687f50f66116486880591941009e0e98ddb0dda1ba401385790cce09bc69881eb22563132013c005004e334c63f843109361eac3d9832519c215d42bb92371a6115de0f586608aeb1bb43758011007640bc0dccc4d03d634c2013c027006206e411e8c7e83a7167400286ed0dce02142da823f0c6e42cc63f8d59085e086401883b70f5e1d3464484591941000e0e992f9000619bc3358d59047e376a001c029000615e40e992f91b7e00142ba8d6d1786106483545758b9600a40029059178617b420c87f720d63f0427d8de31b2a4bf465f44fb808a3a6225fc0491b6d125e6b581ff1879101601d84192181074e01484bf1b59000e01486ed0dd6068420280030b2a1a040e98497097f4b6c6e744978aea35b46ea8029092e3d9425f823f25d635aa24bc011010d074e0d086eb0dda165400881bb0d0200a424b857509f6074c04384bf897e30f20e9c57505760b544a3800503a513ee0028575057613ec16a894703a7074c337823f195634f48418d508aeb19ac4a344fb805201d47b2823f03fe35aa24bc01103760aec0028d831b921a742098cb705aa021c24b8dc3097f08fc7b240878832021a24bc497128d000e01485b50006074c33584978cda373c1cf8d4883a700a46e1866f1a9a0e7c6ed4003805216e42da85970b9600140018dc31b0e374c2f687f70fea3f043d992fd064a425465d8cd9192e03fc0338c85224612b42e08c3c80071014002800309c62f0a001c5b90b2e101401480050dce1ba4001872d1b9d000e2fe85cb074a1ba42f687f50f661cec192909500061cbc34e8cdd193a019c24b86c5178a13ec20c824d188a074c25ec1eb1a55125e5dc85c108323112001c5cb0bda1fd43d9800321a110162e586c300520f241d280050a1614446d68d7f099a167420285b50b7236c46db866b0bfa1a742f687f712861ec2202c59d000a1bb428a86eb0a16140c37386e90a2206842ca84051b62021411f86371826351421780310cde3edc1db44058cd617f441e8951125a1b1481240298052105c02484018a22140c25040499baa496a014c029000a012411f869506321b9c03c89d713a627343088c551bb501262fc86930092175c69881e31ab101262d780050dda1bac0d0859500f22162014c0290836488428583c90b5e0d7493a40298a06144497a80291af217e2014cdd5080a496a002c3e1000a439401480491fe64b64200807f07cd105637686e70d1618da200d0e507c201247f9800500524b646d4807f8ad601fa1aec5d11e310c6628a8503047e2064223407f8dce1ba4349872a809300a41f085f900923de401483e10bf24394002869325ed012628a8503009231dc345844680930d6c3168695048d00a602490e5000a0d5c9698c391b3644dc1f5802925b901c69708c3107ca30b2024c00521ca0d5c0388c3107d20f9461a8049185901c6002835707e60fb41fa8d7b1b2e012689b80298052125424b839905c100a64678c76800b0f84002906900fd001603893050092360c18c84151b8600142cf8dc9092a00a46d64319a60a44bc63b400580924c140388d8325ae176c6e3850b075a068428186ed0a2a0d742dd86a51b9a38fc69085bd18ee08641f08ff3226e0c643f78dc318ea17f42008dad005200146e440299baa4bea002c029033610bc15d869d00091006024930500e2360c2dd83e10fde4b5c2ed831918ee0d6c12381a10a160eb428186ed0a2a0d74352913706ae125c24a840105c10016358807b0009100628586e7097a373a002c813102e1cbc3a680050161012603883e107ea17a42f581fd0bce07fc0f580491afe34f46ae8d15047e39346b687330e9e31c46c38d8f1b16093413782e7095a1a743648d8880930eb41e486ed0a2a0d7428585030342012463b85bb226e4b5c7f982191c7e1a9415d85db085e34946888d2d1a5217248528d2b0ffa1a7420044bd8ad61a5c7cf41079afe41646c3874b1b2901fe9828c390bd2041c2ba8071185a06842dd8e3f18420f8489b82bb260a30e403f87fd100e07a43588c2905ae3112083c1a100e230b42dd8e3f1842066c96b85db1882142c1d685030dda14541ae86a5189216f41f08049063201fc61e87fb0bfa1f0434e8c451baa17246148495182a055461a407fa5ae176c6208ff3085e31dc10c85bb260a30e41ad83190fde091c61e92e7214901c60d086eb0dda0eb403885950bb616f428585030a2a0d743528e3f00fe0fcc2ce83a307c241a46108c491882114c608825b020e0794612410783364b9c11f8c3d0bfa193440187b10d3a31140f48d6d185103ee34b8c4c80e301fc1f783f307c201be2dc85b50b3a0e8c22980fb009a01bc03880651832308461a8c3d188a30442e28451188217f412d81071c9a3122083c19b0d3a0bdc2bb8783038d) (ReplayFast.packedGroup 6 0x174c2eb8da11b4a34642fe869d03361cba015c0031abe00ac0018d5f0052068437586ed0b5e16540018d7b03f2079c6a08d19063242846698c8d18da10c4074885c8057175c0f38d18804f0004982802b1ace079c69085e3004e4c140ab8d6680574c14000839d1b9d009e6d6826b25c500060008027000600ac0248da11abe07ec0f48032805700ac024c08725c900ae00180491861009e0008003004e368402e8d6d00561002019cd410066346202ec003020d00ae98192db1b51009e000802708a20e746f04027800211440ff8d6e80031794000805d00c63d9401480010372018c33585bf00ba01bc11f8fc103fe00a42cc800506ae357401580270936022c633423f8b7e19ac2fe880303d607fc1da8d1080df00a42cc8005222e30b40148599000a140c2888fc1004e303466985b900de13642504063837201742df80290cd617f42cc8005047e1fdc3fa8fc10e76018c6b683b5064a30b46228027218a30341378c14876b429c39943259ada3f040148599000a07ac68a8d2b004e431462e8ca704df08f49674063984a018c0f58d0c847f00a42cc856e837301742df80290cd6166400180051af6350461881071f6e00140138c6d047a34cc3208da305aa4314658410783fe357a045c42f047a031c302864080bb00a42cc8003000a140c28880871af6350401884190f021fdc7e0802718da08f49358640806300ec32185150a16436423140018062021c00081fd1859000601880290cd6166430480050d3601740fe8c0d1a6631141d185bf000a000462481e51f7e3082037cc3507fe01ba02ec2870bca3d92024c5030a22022c89584a08063000c01480050b3235ec34d8c6d03ca07f468c90e3186100a6001800500ba35ec6cf85b5047e35040838d9b037230c401d81bb057600a46d0866f03f6357c04582d51b4601246584029837230c47bb8219010a31b401881071b3608fc6a080050dce1ba433e8029085e126c3d7874d1912323491084710e5636a20dcc1071b3608fc0fe8d40820f08fc6a085b5082a1a2c9308c3103c63464232900680bb0684982805d1b8616d411f8e3f1a9234840f180fb810e30e202ec05d047e021c1cc849680bb0d6c1a8805d01f634340f5808700b103ee0f281fd1842021e201906880c70d6c1a8805d9faa1cca02dc60d0e5d01262ce90c508263f042b9911680531bb4373923c804f00c497440038006009c26c8048804f000c26c8400800700140018063004e00a46b18db903fe07a40fd8c351a3a35142f0823f208243c46d88db51a5e3242014c05b00ba106403180290ad61b9c374872b0d2e3d9202ec0270006001437386e900b615ac5df8bc9178e170c28f853d0ab61f6c3ee8f891f1e1c2c383833706ee1bdc33585fd10021e0202dc02700c600a46bb81e900ba41aa013c003005237346d680630dd60d443748357004e15e436c86db0982335418e805b080a30e202dc14b1acd00ce34381d2804f000c0148dcd00c6359c6d680270dda1bac019804500b61784980868119aa021c96f405b9ace34840f3912b187100ce3568576804f018c0018029000a0d44374835700b6360c6d68d671b9237346ea8cb7006603ec6e185a121321eac3d981071a42079c2e78c39095a009a083c151037103ee374874b1b9d016e374805b0b3a1664083405b897e018c02d80fa80bb1014698405b9baa170c0318003000a09bc6b98d5d195e00cc84c87ab0f66017463d92ff199612b402d83ce80bb170c1e4800506a21ba41ab805d1a220f3c0f584ad1852009e36e8027063909be0ff81e9037244ac61041b99baa10146248c1518f6051c60c40fb9ae207fc0f48c45080a34aa031c00300c60e746f2406380c60e746b685030a2212a401480050dd61ba427d82d5228e165c2bc85b5066a1b6418684ad225606e46c18c391b86348401585cf03c61ed46a48fc1047a0edc2188c7480c7000c1e480050dd6142c37485111afe36e46b68db700c632cc27d85790db240fc36d406387921bac28886e90a163df42038d1c800700a41e4806301f6000c137841e800703ec03180030cd2172c01483a5000a35b420c84bd0aea30e4622859d0bda1fdc3fa8fc10f664bf41928c1518320ed427d45758006018c07d84bd0b9600a400285a509f6165c2e0881f0ae9170627d8597000a171466a85c10649171627d857905aa451c8028d210542078c6a445a580c635b42bbc5030a2212a225ec0051ada00a46c190590b9619a42f687f50f660c946678419185a140c288857681f7018c00186690b9600a400285030a2203ec6b684bd1b0641642f687f50f660c946678027185a15de25484fb0af240140f58d148aeb19a42b7c0050bd912f62ba80290cd215bc0138d6d0b960e942818511076a13ec25443b5800a15e42da9005000212f462240018b3a1a742f687f71f8220549799099076a1abc0008c3c8aeb00a4334856f004e35b42e583a50a0614446e48c390b4a1a742bb87ab095213ec2bc85b5200a370c690819b0e5e17f42ba8dc68aef169400290868adf1b0c1e4850b0a22135c2bb856f1b9d15de00285cb0b3a17b43fb87f51f821ecc19292f30112306207dc063000600a46d6826f186a07f46a286971b7d018e00186690b9600a41e480050aee03ec6d68d630b3a07a42f68d1d0fea1ecc1928cd10b8a07fc0318c348b8b)) (q (ReplayFast.packedGroup 6 0x14ec07d46af805616e420989270a7a32542b0833710da339c3ee464d892e055c326887a8d371a6c38e84970046004424d87d7023d1aae1b388828d4b14bc7d2469b892e172a326c5870afe006400880810be63192209c41312c1125e0b2845520fa066c4a0864d08aa125c32181570b1a161c33386610d0f15fc31b85c5032219f420285610d0314f429f88bc880b1f6c3ee8f891f1e44348d7840512c119f6000835b05360912338c3ad075e237485d889a8cc3125c23285c1121a244448b835b000214f496488c5053602fc121464d8dd2059422a907c8c1b1c741d0460582ae243a18cc29b063117f62dc853d192a158419b83790fba211c4398ce711510ffe1ff88628bdb14842e145e98a3616e40b28fa48bcf21e401588f08bc715743e287e08bc3136c093822e8ba30594374855320f9173e92287dc8b37059c2cd45cb911e172601589568b7b16f443945c58a3e147449345c38aba3eec8c045c182ca14d47d245bd805622e22ddc32f03560a9c8c845b98a42147443f45a586ea32022ceced11d6e3b3473f8d031cb115ae3928c731dca14dc2b5817b0032004424c81570102243c3458c648b371ba491645978c561bf22bbc6e9217910561d783ab0c5a10522bace07073238122b9c72522d515be3d082c48ad7004400f86290e4a03143158ee48acf0ccc89044bf87560ec435e84bd8a5e12a224dc3ab076214bc25144978dce059429b8fa488e30ab419982e0888321fc4498875079e463221fcfbb0ac50606066818088630eb46d483ab07cf0064008808307cd105629a80bf088d104e0158896880f0a6c7d444059256463446e419b88d6066a201c00119fe370c0f88d4c8337055c00c80110ae2100c0cd808310b201e462644038ae2004400f816510f621642338907018602a463e4401922200ac43d43ff915e034447443fb87f6247c30b88d087f7184430988ca876b210c015886c86330df4815415780220f8400c808307560eb418c8351076a055a1e7cfaf105d055e1d583ad0632055c1a843b58d2636621a8cf5507d60fd41f88f5686330d441e7869306320ed21e7c3ab075a366218cc3ad07560c641dbc3e307d238e21dac3ad075632d21aec3ab0762311a1a8c57f0b0e0f841a883ab075a4af42f88e4486a315fc2c383e1075a0d441f183ef0be239021a8c57f0b0e0f841d58e37075a38d41f485f11c710c6671a826b87de3902083c86310da184c426405d8a7e0dc43b740318bfa3ef2015c107006215b402e83ad0056066c2b8826b07c6369a015c05d075a15c401583e31b51066e1d783b10ad2159c28c415787c2161c2bf85f0806300c44a0408b811622fa031cc23187d00c61d5803102ae1f743ac8f8f117e20743f487b702120274356806282af158c26c8156806300440b6801f0186041c1f084750062066c491836b0d46219a0cdc107075a1d643b687dd1062158c3db83ef07c6248c2188e6f0d2639c2018c52700621f742b084f31246219c037c19b1b0900c608383e10eb201bc2818505064a00c48c08318864b0064008808280633e3c3db8759103a041c1d6801900220eac10a8f591c7a0fb47af869500620884077884d03c6375c3988f108633214c6c288f480630eb41d58f2d0d2600c2183c19d033e1cda17dc375258909be29387a70f6d09ae2b88dba847f0ab41998c3a82af0eac1d88fcf010e055a0dcc2a705f5041e083890f08da06e207dc0fb127506e64a38cc910cd066e054915082af14b43bb4107921e1194491405d8ae215a402e40fba3ca0eb470881371179035626d893481173ec43db40878d5a042486a406f87560ec43ac8f8f117e1fa408486ad095101ae374877a80c71824909405d875636446ca85671f49016e20d80d480b30c1c86d40538bfe180c14040498af2160c31d40319bd61aaa014c3690c26147c37b40058bfe37ec31b40038a563e4a000c049000200140018dd500524bc49774001800a000489b800305ae3754657803100932124000403182a630a2002c029000a00ae2b88dbe800b00040148c770056000c6ea8029000244dc16b8d63000a3fca015c35b088210fc1238dbf0dce1ba434b872a800b103c9788c348007000401480030b7613ec28185110949000e014800125ae44dc15d80050062103c20683fb005630a46b38d631ae2357c2cd8053000635cc2f081eb1a2100ae0008031081a103c96b80490bc200ac0ff81e9184100ae014802a80930004018840d081e00a40158f65050e00a40008031077a0fec207804902ae0e7c6df40498a1600a428884cd00024b5c2de913705761b9c02c8c45189230d461885990d3a0e9425786b1179e24bc5f9805b102500c600085bb18ee0d6c37386e900d61fbc1238089006241ac019c69725a900c6000806b011200a496b85bd000a4c142e885d30bae00c46148d5f1ad6358c6b78d731a220e942fe909103361ed46b8859f0d3a1ec2018c35706a2174c2eb831f0062142c28884cd184231246188c3505da12bc5c840318bae079c976402b9b5a055c61c40298052000489b83571e8d00a60008c770732233a013c0891899000e34e907f20721ac2000c0030002009c01480fb1b3500a62d793051862106c1ae80311b41009e0008029000600140138d7b1b360e8c2d085af00563aac6b68cb11b4643143d58033250236a2019c5bd0ba2) (q (ReplayFast.packedGroup 6 0xeb41d785910546118c23685f0820f008c0cd89410b8a10547ff40fb8a7a1582018d02d0047008c44780230336250408383250c5216e401880fb092e15843ee8759211a235207dc94124e614e429e853f0a761a0421880fa864b008c447819b1282041c290835d0fba1d648c0832510a621341b38173021212fa192c19b1282008c290835d0fba1d643ed8f8d211a0c941f08557032d0f8646e854d0aaa233406a889a864b066c4a0852106ba1f743ac908d0fb6041c03f815711ba0c9403f83ad075e19c4072846286bb066c4a0810700fe15842b1853909b21b240abc71d2029041e01185ca815f0ccc05740c58c264aea011c5fd0046059401885311f4a004400f80c5032233f40cd835d033625042e285390ac21f747c7846d0a9a041c274815686bb25042e2853906ba154c2a685610fb61f747c68f8f221a0f8437b836506d2230a1f0c961126e03561bc8af8804717f40b280310a623e940cd894100fe16342bf83ad00460064008801f0ad618ec7e187030c0a0f840628191073e05ec2a68457027a126406a859d116a049c49a4605833615ac23a45fd82ca00c42988fa5033611942f8c54d09d218122f4c6d303ba07dc78b45a1873e0e747768e2503e63c7a24bc843109a322c24b885c89eb13d43ee43fb9fde0fec0f681f103b23c2a1fdc3fb03b64a22038c07f00e1110606891c28807058c37283790e110c9629e85610fb61f747c4875923a2234464988c0820f2314483918d122101c638e9198806b09cc02c40318dce1ba40cd80710062055c4a0810708ca23144888035122d041e37386e9033601c42c6857f0c720d74192407188da11a401881570dce244446280710b1a15fc31f89070c2e17f2038c0710dce066c2c6857f020e18e4201846506b9100e37386e9064b1cac6ed410788da01c6018815700021b9c37488c51222245c03886930d2a1a2c6848ddb043e3562038c19b128200d629e92c9121900c633085f10dce16342bf803108d218e2018c0710be2140c1d683af0756111c2018441085e000403f83ab0062362469e8cf11b0619ac10f88d108e62312018c07f020e16840008dc719f635243368035043e00c2083c0010032041c67481f725663092083c00103e207f49598c1c80e317c42f480cd09b2140c373819b12820eb41d783ab050e01c40838325088e367c6c38dc3013a0f9432643258b1a15fc3488638820f11942f840718bd20a1c2f880cd09b2140c373819b12820ebc1d58609088e02740388473238e041a038c325075e0eac2f885030c12111c04e85e9050e033426c819b12820eb4038864da38e21622f8c5e90dce16342bf83ad00220eac31f85f10c9a198423690d900e2241c4628617122119862c3857f082e17da326c5fd0d26376a2fec4030d2e376a2f8c58d0dce15fc31f835d25b6376a2f4c50b00fe3e722e8c73f0ded0f461ad83d08b930e6477145c383de07640f88e16893700640288fa506b6000412144919dbe3ba40f18e0687f73bf40ef8f1e80ff01fc4a0819b8ada066a03fc5c30a7a0fec03f86430922126c2b581910b8a174224dc4910b8614f41fd86430b7217f464a856109360ddc3ed8f890a7a17244788191005621e224dc1670aaa126a2e8d1490b9346bc44f870c8b8701fc939895c8b8314f438345bd887e460225ec2951cad124632c807e890f0a540d58e5a87ff14f42e143fb88d201fa1d8ccdb235d0d761fd894d11ae1854493407f80fe17441ae856d00fe190c1ae83ff0cca0ec42a986e90b9210c40cb43b19282154c37484d9076221e44218293090e224c17d840510e618440b3881b10fd121e38e894109b2101430486fd09223f0a22ac20b07161ba42c6857f00220a6c12382430c1218dc3068d130375102e38e87e487ff102c03f86650aa62224015894d0dd20d7421888e91282222429084d9115e0ffc89a443182ce10c2205c56d06b9101690a8562880349943ee43d18002091203fc35d0ada11541ae807f08020f84192847507a217044a084d9075a0ebc1d885630fb6104c85d85bd02ce206a1e8c3e10b0e15fc1d683ab0a663e942f88c4308160f42200c07f128211541ae84d9080a11d42e084010ac614cc3ed8fa502ce17a2202c07f0b1a161c22a866706ba190c2024431875e0eac1d88489090e12f2202c465128213642c6857f0ac61f6c3ee8f891f1e10c431b864d02ca06447d2840502f2101a326c4130d5e14f4386888910fe224c19b8cc288630f2c352407f88aa161c2c6866706ba190c03f43e7989a07dc6e7407f92820eb41d583e700fe10c4220c3e1064a01c2218c94107ce01fc1ce839f0dce10c423a8661080110c620c8f6487cf1b9c26c858d0afe10c41f3840108ca18dc357867d08810f9e1d68da907560f841f344318c9a119421886608c9b1b9c2c6868680e301c496945e9875a0ebc48b90bb1149166e2f486e70b89126e37386a4892f472c61f435d892e055c1ae849b08ca21ea24dc35d02ae00ac24d84651221126e0cd89410a420d740ab86e70a66126c38e859b08aa116433284651f4a238c42c88a501a2327a24dc5330dce066c4a081570c8611542328fa5122e059c64a837911490d7624b819b1282190c2dc869b08aa193435786c90ac21f6c3ee8f890eb20d740b9810909350d7619b83630e1a23f435e835c8d93066c4a0853d0a7e) (ReplayFast.packedGroup 6 0x59c0bb8cbc81ff030c304804f1f360df40bb820b01fe15e4319906f03f209ea0fdc3b71c6907e6009908083db07b42d081f903ea459a0fcce0503fe3ba20f6c1ed06ae07ec0fc8e0a86af07b477881fd1c0d07b60f6882c81ff0df40618609009e3e647d5803f0021030e1ab800105ba0df41ad80ff04861aec1d086e70dd2045406192d481ff0df41d0857106ae000416e835b0dce1ba41be83a1076a03fc14086850e550ed637386e906fa0e84395835700020b7408e835700020b7408a837d07420d6c33f8cfd032e0ed414088250b0d19fe1ab800125510ed600086ed0dd60ed433f83fa818700041ad83d1048619ec25540138026002406146af8c6a338a352d1f70459066610981988d43199480d469b8fce03da34ac4db0abd1a1e1d587148d031b44365821e8ce3136c60b46618a7e13da32fc5370232471232ec3d31d65007e105827b1f52007c121464f841602cc06e91aa8a97152c39083810e29193630492508c7f153c388461d8eb23e3c45f8fa10de90bbe32f865b043d0bae17782eb1e0d0bb675c82ed1d61183635e84eb24310eae2ec8fc30bfe0eaa2edc5ff0bb6087a302c0f11efe05d22fecf4b1eea0bb478945f18dbe441c36c40118022307a2f3c0112455177e0088e148ba300448c445cb802246a22e2c0111d4904b6008812c8b730044350459d802219722cdc0111cf5165600891a28b230044866458d802240722c3c0111f8d15fe0088d9c8aef00447fc44c5802233da255c01112d9126e00884c488ab0044666443180221872209c0110c9d0ff600891de87cf00447e943e3802240da1dac011205d0ebe008901e875b004438043ab8022404210fc0110b290096008802483e31cac06d41498a3e14f42e840ff807e3d82019c0ff219d009e0a4821f004e0eac37386e903ea07c40198d388757000437386e9075600cc67443ab800207ec67642a3905e3e148c0422184420a8c570861115c90a8e30b861316dd08865b98ae90c2a2e220a4c2210292009a112c6ed0dce16a431b419b8002066c6748c63044a3532110c21f0442000467d8d6703da3522110c0270dce1ba4019421f873a009a041c083007205ea10ec00103e2079467241f3800207c40fe8c1c83ab07c40ec8d20833700040ea819b19fd075610f821d18f1066e1108c58831b00046868ce903ba30920a4c6930bf1009e0a4819b004e496a0a4c1f31b9e00046848089189a07bc6278d58804f07cc6e780011a1205240ea85d71a6207740134149802206346d481f31b9e16b48768de5033632fc0008d090dda1bac28585111b7e133425782a3121216542eb8d3103ba313401e902902923382151cdbf03e6373c0c68da9000234241f582a3189a34c40ec805b1ab107ce0008d0903ee009a0c6c1f300023424285851107560eb46e781f103be35646988c712116063426843ad8336140c28885d520da12a4281851103aa12921d5ce4d0bbe0eac6e783fd0a06144483684a0875707cc0008d090756313486e81df1a610eae4028ce11c9a05346df41f39aee0004684808903e63132151c01103461bb437583e907c6373c6ca85d70b5a16520cdc0110002342437686eb0a0614440cd8d59011231340fb81dd1b9e34c40d185d70b2a41b42d68c4f0941066e0008d0903de076462684ab1a6106360008d09189e02241f3407f8dce1c94038cac306bd00c600c824480570e048c7402386a60b7200fc0110b6a333200cc011098a0142008c07f00e2004400c8871003e06441da401983362504038801910ba1474008803110c6008c03f853d0ac21f6c7c48c93244e214200fc55702ad006603880110322210c0b3802b10da1b9c2999202802301c4423803110c6008c0cd89410022007c9038843005621b4205887106f2006200fc01100e2211c01888630046066c4a083af0756059429a80bf0aee111c438863506f221b428f801994324b2c42840118022066c4a0807110ba147442380230032007c0c680e708620a8a008c19b128201c442e851d0062211c01180190022007c061818d01ce1154151ca1910e106360cd894100e2217428e803110c6008c03f83ad075e406c23188510aa60dd4965887080e30634151841300e2059429a857688270a8c0cd818d004601fc209829b2036065c29a80bf08ae126a209c18d0062104a2b5c37915f2136c8e44413928e22d44ae86cd11d90a8e0c682a30062008c0cd8941128e22d44ae892306f2489428e8a1911d90a8e0c6807f0b1a161c2bf83ad075e1644038855308620a8c231418d80fe06342ab81570322172a0c6c95d0ad6008c0c8859b00fe06349138412831b008c0c8819b128214f40b3807f0dce14cc4478fa50a4206342b0901b0fb6286c476459b8062251a2b5c031128e15ac2cd864511d9166e2b5819b128215542cd8c9506ee23b22b5c02300fe489a25fc29306ee45ba209c19b12823ffc209835d0bcd01c60cd89410062008c4a3888f116a1484038895d14320de496588ec80e301c42e5449785324aaa218c07f0046041c80d81650b0e006437484c910224202057c37b015d10561998ffa87c314f4649435d86ee4b2a192c3810c190bd674692951e79041e1be829b1f6900c601885cb24e62574011819b128200c40c8810724e61a042b087db1f123e34192820b06fa0a8417a88b4864b01fc2c685870afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68e00783e68343003c1d7418d801e0eb2038c00f043d00960078024803b422437f400f80e216242c0800f034606841fd801d0be61a2400781a5034209140c64071803a003c2c4818d00e240f420881d480e30074007839300e11c460f78e1a83c7078c707401d801e1c4400e874a8f63141c2544711801e1c420eece0d0f623c540ee8e488f6307dc0ef8e18869f0d3c28687168f5f492c7878ef303ba38ca0edc1db1e2d1b4e7a68f0f03be3bca2f4c5e90da63b9c0f58ef68f5714f496445f58a7e4b2200bc39f1f95003e1cf83990bea068c00780170342020492545f5873e0e646ba85f48f5314f428f85608f433e247c685450f42060a2fac39f072a17d23d3c12119ad1e868c38c328f070e2424d478198ee1f8a39ac74f1be50fe614d929880fb17ac03e83f8862f0c5c898405580aa023439a42d785ae0bfa3bbc2b323651dbe23f881a890b0a747d4443d878e10f421c84848ebf003400481408cff19fc8c0474d87060d4c15a85a084eb0e1c13a4239800208e2306c52f0c190ede1f583b686970d2c5bf473f865a1d7a39bc00124b910561bd8414806700fc01947318a6647822bbc34d0aed1c063118cf285d30dbc17446df8dce474a180c38306011b661c28e5e87170e2c7d145b9870e16e2368c1651fc91b261b48cac8d1b16a446446878002341a2cac3870b2915de1ad85768cbb153c34087148bff153c2c7c38102ad0bb623e84e30cb9055e38e868702ad0946373926e843b417c176413b8242434a010c20b248d007609d821d004200720d3c28703363a6c1288f1a803b0a1c81e8609009e069c0d281a10486163c05f801d0bfe23bc46f88f311ca0d9429186f7105e1f1c0ca80fb11cd17fe1478864803b163c4758287034a068412180bf034600740c89093245e1b7c1c8839d00e234c41288ca0834f06940d386e907020d7a2c7c58f11de1a3443482931291163e14381a50342090c04e903d0c12215443b883f0d1a0a4c442449b8dce0d7a10ec7010275062e1c5835e82770a1c0c640718db20632010c6e7093600847d586d9073e2b0a010c0710936163c2c481a3002e00840d0801d0d920e441ca839706fa0dec88087110da2062c33390930dbe04ec10e819b0bfe3b640a38eac843b0df410e889c85d714f425f407185d601c41c087308937003c00e873701821cfc24d474b8346005c0d090968e7f0e540c6418b802e00740c580e68e770854088473780e21b2438883950e63126c0cb472f8a7e3262396c3630d4513962728c9a8bff068c7878f531d263b2412d889d024a2382038c1950ae217fc37381a5034e1c441ca8070890b121428c4711834a0684121818c8d93059c37386c88e1347fc33047078c8a1272380c1a3020e0a6c1be903d0db2443c0ea46df834e068416e467f8eb21f7433843cd8d5a0f322c9c53f20410bae0b382ea8a17266c6d791ae8a07391c76981451d51139e28f855e879b042427042f7814e05ba176c0270ef50bae374838d1f55094e29b817a831b06341bd825306fa0dfc00b802102760bac469828911d50bae0d188b111d607040928eb084ab095417582ed1d690bae17b82eb1df9095679282eb1d71094e0c6837b1201093e7c4879f049e1c3210ec8df06f60df4470837f002e008409d8125065a0e44764419b8c860bd412a82531d0d063610e86df11a62194007801d031a03040cd8609109e222a0c6c6df004e08740c686e9032224f428f895911620de42f0905f1261087636f86e712a506360c686df004e16042c986e70d82140c28884e70cfe12920c6c21d0b1216042f9818d0d260e820c6c21d0b1216042fb86df0a161ba428881a30b260ccc36d870111a6256448086c712621c1c1e6818c8e0f0a544324701834606846a98d0503b234b210ec6df03ab068c0d081d51a9233a40ef8d0c83ab068c0d0821d03aa33ea36fc1a5034e1b7c1af41e583ca382a248c4911c3a077477e46df801e005c00e81650182014236cc1a5034e40f4825835e8da318d481e46c986fe3eaa346c00f034a068400e82a10d1a40f235dc44f20a119fe0078021032a047a33dc0d11d1106e636381b88bff003c00e80c10fca345a2facd771f55126e0b286e71f550ed636a84c8871f131480142e18da218fa0fcc38304160a040b2835f05660ad400f80b30172009207fc0ab01522882061c9dd1332267c30889a28023004489f80c306fa43bc10583550d7612ac1d080ff05c20b747a7849b241e0e3a008c0c306fa082c7d58f9903f20ed40084401866e10022e8c29901f10ed61be83a101fe07e412082e5041635942d880c3076a15642d085d121de12ac05c80e52209174612082e50b621bec7d590ef0bfe19ec2fa86370b0e02fc0cb45a18502115413d43b583f203fc1be83a1076a168412090128b4348641dac1f906fa030c7cc8fab04160ed4008c2450362010400843b583f2110c07f81f904820b942d883b506fa030c7cc86370b0617fc73e43b583f202741be820b1aca030c7d590ef07421c943948ca50826044480d84ab017202f477f8f0113da25bc35686091fb107e60618f9b06fa3e641058243035e07e42e880dd1ad10d5e07b87e70ac10b3e08889d083f3082c121837d01863ea42da8d651f56167480d8069020d03fe10580c306fa03fc81a913f06bd03fe1be820b01fe091406182cf06be) (ReplayFast.packedGroup 6 0x1c7413b434b82060a6c18c834b074f01b40a043a58a5e47ba1d1c4110d7e0ab419981b105bd0d3e3908fca867b14dc31a8fa7084a02fc8af849f088d0cee1f191aa85c306d48a7878084df06ac777421d8b9e317a043c17d032d01be40a876d043a0cf44aa833b09b209bc26d84df1272245423e806f125242fc043905680df09bc40a833d12aa01bc437426f85c222cc0b3821d067a2554371876d0a420584137843506761db429d84df069e139c48c433b8eda087429083a9074e0cf44aa86e302c2447c1708815067622ec3fb816710de01bc49483438ef61194013433b867a25541a1821d02da0cec0cb43438eda087429083a9074e1b8c0b0911f0a760e8c1d2826f0686125448c85630fc21ef41fb84e788ca242a24ac26f02ce0d3e374880086871db410e852107520e9c3718161223e09bc374853b02ce1ff442f426f843a01bc32b826f10c101be10e876d0a4201ba19ec21d0eda14840b083a9074e0cf440c84950b1e14e488f433d902a256c29782e10eda163c2ce855709cd0b86170833d0dc6255219ec21d0eda148429f816108690b863b6853f102a087429082e10f4a157c19e87db0fba3e343ac817302120d0c643902111f6240c1a2c6bd08e10d0e32e834285c30d0c23e852f09b20d1440c854f201a478c37f86b3103e18fc170834e903f0eac2ca84cc903320544ad4345902a1c744ad4343868a0d0c3b64345926608743b685210f4a0d142f04817803e406a24ac52f07461c741c98d93092a36f240ac76d0a7a087429083a9074e477471747f78eda14ec29e89388b37196c2cd46fd8c4a1bf2300c47d18d50e4e38e86fe869f1ba41a783930a3218047e144619a0211f42ab8461067d0bbe1e183c505de1d0420991bd1a01087610e876c8f77027408482528bc715440d2818e843b087444644b98ba602ee12885f2816b02d405d802484a316ac2d486e0843b12e44aa821d09720d0c2f182511242147429e86e50ac20ea41d387db0f7e058c3dd45e38a62136c4aa895b0b3a24ca273c4db115512e63dd853f0dc6147c0b18435874e0ea43df8fe88687136c499421d886a223425c876d043a139c28f853d0dca0ea41d387a5223e0d0c4e186c30a3e157c3f087bd07460e942f1819107ee228c23e87f689cf1b9427381911155139e28f87a4843b10d449984b90eda223410e819111660594960881510b60e8c1d2905f09ce241240ac6e50a3a1e9210ec88d09721db40b28191116e205410e8924902b12e40b1876d0a7a1b941d483a70a3a447a409c45f09ad201602191da8fef138c82e44eb84a614dc27586e08c1b046c30682528973223425c87f712aa256c44688038a6e1672400c77b1241118623084d68ffb1dec42d47f7886a24ca3f7c5370f6912e63b684b90f77064445947a587520e9c0b1853f223d139e1fb85630f761f7a25cc53f02c60e9c1d486e30a3e1e943ee84e6886b22343b6843509711d063a0881a8f9f1ab47d34435824e06442f18531086a05ec0848cfd11421f3c2b144358a76027421a88a7017e1b6444c47cf8fbe1f263b0815e886b0e8c1d3851d08691d0624083e689731db429d83a5075212e43a087df0ac5163e297858e8f83154c2dc47b58aa6163a3b6c33b127d178e0c88844886b178c21a47238e4e1f92219c0d11fd50cee0ca87f70f821ff43da88050a4a0cec377846f10010cee292816103260ea41d3833b10de21ac43088450dca469439185450c121fbc425433b8a4a064c1d183a9074e02a421a87c90f8a1db4351833b086622dc2a2895e8867064c0c684328f83064c3fb888d02c2149413787c1085e0e8c1d483a710d61f3c42291a50dca15143048f688f8314941d183a9074e02a421a87c90f8a1db4351833b032622cc2a28955031a256a219d1a50c1210cc37288030f82201623788869007151423788ac88670e8c1d38895129e1494391843325a2236a3dac18d085e1ed494e880192962184443806f87460e9c037431f87320c7a3fec72912891f3e42d88410f9e09bc43547b58f6a22442928924879b3e3c3ac88bf079a1fa23fdc6bd1f4d1fde23389208feb416c07b47ef815a3dba137c3a3074e09ba3f1c3c123b51f060b087c08f9f063443747c187520e9c29280a91edd16de2c884a50b6e476a3dac5270a4621f23d9c6110f6d09be308826e8d0f15448ba415f80f20cc40af4237846e1a1a3a5ccfd02363a4411b82dc8dbf04444f646d98ac61f9c8eb46c9a4321af46e046899e9a392c0f38f16890b082c1598245090a0104012465f8a62068c25443dd815213dc06882932249066621287310cbe059429786e70a321dbc2188199090201c41fe90c324fe0f7401246818bb63eec39640fb8a4603ea32ec52f0b3917fe3458fb28bcf18b420345db8a3a03ea2e2c0ab04120a2c89d86c88b730e04299800e8967147c943855e895f12cc2578ebc859f0b3c5b441579d7a3b1c2578ebe801f003c0ab458f801e163a2cec00f0bfd166e007865c871f003c1c74595801e176a177c00f05dd164600786808757003c1d541f9801e07e22c6c00f0bcd16260078a388b0f003c2e2412d801e04b22c0c00f0b71131600786d88863003c2ce4413801e166a208c00f0b290ff6007859087cf003c2c643af801e161a1d6c00f09890e4e00786de843f003c21841d5801e104a0d2c00f07f9)) (q (ReplayFast.packedGroup 6 0xff43218ea0858306545f3883d0dc20e741cf837d0ac61f6c16084e907fa119402980490c7609441fd923103d921760bb8cfc90b705dc105801118a521265f3882d9fae21643ed8f8d157a427c42442c19e3a3bac79a82c1105920d67398e4708ae03a474a46af8536082c6b044f7829e0df423d84038a6e003a0a7c195032211ec4f2885d069a0e041bd8395072e0e4409f80db18e6100c357883509323c9c75d814f1e6d100e7eb840310b613da42ec195032211ec29b89e5001e218442e8465250e158c3ed8f8d10be2af2430c9e50322065423d8537001e21742018fd710b21f6c7c6885f8cc22d2a201caaf0a3a100a19dc1130676068a42ecbeb17ca2d1c3668ab890b73e343ed88599096158428e8bd2897f3f5c55d8a87097e2b02429c17708f614dc0b286e7034646ac216912c801f154c0074851813a171a426c1c91f59040e081827a9097176c5e74849a0422e8a423c20b1a6d211605c80248807100c560422d8156185411648438a421474527484180f20cc40ae46218c621884038483f97e245945cf483d85320a545854835906a2d2414b8ad8906b0a4c1458b0a90630a3c14c8b48904b20947da482d952a2d846178b7c904b0c4c353904681f736147dd80fa82eb0d8c0ba476f8c12467a177c6e90aae206c240876f071a0bba410c61105d514e629c8fd70fa71c7c8dd47398e721f4a3e8c51f0ac21f448c6481983fe47d2400ca5d10022982397cb4b161a2af43978bce902f48ec6c247478a7e1d1c330481588a6107a400ca5b06ba28a223dc47b17e50ce63a9875524821d6419c86a28f97167c35888070f951fde3758ffc80df01140dd405580de0152003c06f000d1cf6037873c8fa701bc3e947cb80de1f2a39cc06f0e7111ee23d801708ce1fda3fec07b01ed1fde3fb846f002d1fe603c80f289ef13dc8108b2e8fef297c5e789e519922fb23f5c2a125251efe733839f1cf11ea63088293106a19d419c83371f291e967bf80f28b8f01ec07c447b832a005a1ddd1251335005e5f3801717e611ec2e381911bb20eec4f291f114be2fb465c8cc91601171e23d8bf3002e27943d281910e56171c89380e51856406c18c86632009171e2e38b0c8f4b11ec5f98017032211a490d8a5f0d3b2c340318bce8c330a5493e447b97e6005c23d819124e6297c4f28bed19922f3c34e85630fba18647c791788d3b1194943461999922f3c29684250fba1f843ac87bd103a02742328447250e2eec1d9807c8be335942f8447b97e6005c4f2847b17ea147c5f6835d169511ee0c88bf50f4a2d2c10c851f0a7a15843ee8f8f0eb21f6c7c486690dc60ddc64a870b0c8e297c0b08d85103a22fc3f487b7013e042c2cf869d0c321fe43d1847b0f7d1e9628f853d0ac21f743ac8a5f239a36142348b008f030d944f9460f8a7a15843ee87590f020d74307478196ee460452e460f9452460459345c78f0214f45308cb917e10da6037836906f2147c2b08c950fb61f747c48f8f1866419437b869d0b8e167c30787ea8f034b248e68a5c8edb3e347c4909f0a1608448d08024888320cc3ee4021817e101a00bcbe700420f2c4f284410eda2fcc55e8781002e147c02e8bed174214fc28f85610fc21d5c96486e906fa2c34105835f056a0a6403c80f901ee027406688168f0314fc28f837d17e24b242b08b110fb61f84105829b1f1a1d5c8108ba3053201e407b80f9019a027480d8fa90486007c15a82388edb27945f98abd05f62d2a02ec12500b9173e5868b7900f2135614a81ab1c0912ce8299064888300849398bf484bb03441ba8079051e2ce2010c02117cd055632c8106804305544f2802104ba0a6c105837d08822af484f87db0f5111061058abf213e1f6c2ed856317a2137c2328bbc84bb097428f840309661ea2201ca8706ba2aea010c155032e0a84201820b06fa008455e909f08810086150802106fa082c55f8bd1213e1f6c2ed440393ca100c26a8abc88831f6c22044d5888212ce3ed8f8d18de2d2a220c0fb08d22f3a201c9e5157e2d346378f8d0fb6176c2348bd082ab05545f342e996ea4a84584426f873a09ba0aac53d02aa2fcc58692c917d9097655f8b4d0d9a2fba0aac9e502aa0a7c174829f072a0e641cf828713ca2af41bc825d08820da45a584d5027e100c764425d93ca2d34068807924cd05560cb89e504ba173c194863f157a2fcc28f84b3027e2e84092832d24922de40aa811b1d3912ce29e85b30fb611b425945cf93ca0ba62e78abd06f211043b68bf306d2058c3728b4b174231bc068820905d11db6194837b17e60da45a584d586f2058c3728c6f01a2082426a86c31bbd11062208ad884df3cfc6418eee84bb09744f2863f157a09bc09f84031fc509be5868bf30a3e14f44f2807904de0e742d98fe884df159c7148b79226609ba31fc295161909765a589e50b9e097409f876d073a18fc75a476d9d7618fe55e8403824a2e8212ec9e506ee110410485cf08060e7455e8c6f01a21dd426a8e890f221b0c41091f304b9100e1bd820906ee1b944f285671aaa2af463780d10ee21dd426a8e8d0f221b0c410825d037e0c9c1528403249a0da45bd4441961e42a42208a788b9f2d2c1458b0c89cf087c24244958a6e15ca21ac09d04a50fde6e290208753441c19983ad03623f321d3c3891fa1040e08183a684ef) (ReplayFast.packedGroup 6 0x3bda11ac2351d910fe693483f88e5f0a6c105917d080d1c4689182428e1315e488a46b9981e065a357c02724011aa61cb835e8d37452c12541e580f2079213cc37704f1170e7e491b12306073c8db920a84f3066c64a41f383e630e20f2c2790b86079470140efa3da1a6c6fa80ef1ca91a6e8f680ed01d637b234bc2430b6a13ea343d20f215916d612385b50485192e3d78cc118d1134631f854d20ba1344013835e8c7f1444354835e8c5f147c28e8b448c4745cc03843e382620f8c18b44d18d52133426883db1fb9187e30889708c1f1b5419145cf84161e0a2bfc3c1083d15ee72380e91ce50bc60b482f085af0b5c05b802483171ba4105818a8a731a5c3498c688a0f3fcc2d68ee2892714fc3dc44458926111227bd249131512fe2c282b8888b0ab419344438c66188c03842d785ae009221dc8f9226e107a214c8190d11104e34d856288070004929409b826a06941f1809a87ab147c28e8be0877b05941a143a58d2211d2174c55908e90b662b187e701f10b5e1f18cf4858311f42a8868709ae136436189c284df00e412942678c421b8212acea11d6506660598844829f082c14e82428233070417c4113a30646dc015410d80b2072c10f867c810b1c44773403f801e4414011808508f61f9400789e50fae00fa042c47b00460e92024c559001e065a011c47b0e4e2f9c4f2800f08f61c740118a5f161a473429e8bf480470e7c1ce8023002211ec38e8727001e27945f3820b227a00fe52f8bf5109600fc5e7402388f61c9c00781970046131423d8727001e1c9438e89e500922794007847b0e4e1c74392810d00460f2c0cb839d073e0e5c37382ad20620834957883102261b0c04280ae82270ab473490fd063a021609681af101613c2011c47b0e4e2f9c007847b0e3a1c9401187fb14be14843078bf4804711ec392871d0e4e003c4f2802300932f9c4218801009200fc2ed8bf4807f1f743ac872d16f1008e00789e508f602141ce839f007e008c1209218807f003c23d87270026065c1cb803f022a05042094023804645dc17240858e4a1c74393808517ce043442188010092044c5fa8b4b0d020a4c5bb41138dba0e7c734883f16960d745fa410da18e210c40080a90091021639387250e3a1b741cf81111086200441892190c1201240548e69107e2d2c4048bf480932f345e9835d167d003e024847b001e14dc2b9863f13c9014e02c87f703aa09f2024c47b001e1c9463985370ae618a44f280530092050c3928fc3242e0b5c14f8573010a159c2e74101835609ba042d2b90669014e23d800f0a6e1c947e1861b0c4a31cc2b98629032a06444f2825319de012414f921705b20cd4029808516ea2c240808bca810b0a7c1be8539010a2af2080c1ab0156396a042c859022604643ed876d17e9014e1d6864a809306545f3847b001e14dc2b981910c521cbc4f2400f88f614dc0248fc318e616c44f2800f0202094c0b286e700a620f441880b90476449c1be801d06be1b442d082c10669014e23d853700923f0c63985b113ca065406d800f0202094c04e8191021a0df41d0814f1fae110c3eb8859066a1f8404287570c7603d40668052829f11ec086837d0805043623d804913ca065406d810104a606440864049832a2f9c1ce800f08f6279402486e1033220f40a78830833327940c8847b0202094c38e810d013a099c12a856309b24a1c82b85070331099e7eb809d13ca095442c414f8022211a086c09d021a2af2024c39708f61c74007810104a606440b286e713ca012441e88310c6202e411d82e906be0acc1fe874c80932794080847b04a61c740c88fd70df6099c1ce8609001e02740a78abd07aa0122042c09d02ca1b9c05f8631047621641af87e10eca1d32024c1910202003c23d839d0df6094c4f2809d0e3a18240a78fd7072e14dc17482670fc21d5c07a80cd00a6012422287b103310126042847b24be012431d908104a20fea174c0bf047620b2160c2b307f9099e2b1885909b24a8a007c47b020206540c8853713ca0a1c1cf8fc3001e036c7eb8253013a0954221885884ab1f843ab91d4846b0514753414f897e04363848b4a801f11ec29b8395001d04060ca847b0a6e27940bb814f04aa036c639849902021abc41e8f371cd64a1c85480ab08ca2f3a080c19504aa279406d810d250e1194080410d88f60954639817713ca14dc7e1848f093205943738101087614642bd88348203053c12a839908f60df429b8fc3020231cc24786b30232044c14d85b100923bd42bb83fd2316214a080c47b18e614dc7e1810d06fa05943738101186e08d4133857b0f5d095627b814f06fa05dc0ca819108f614dc37389e5073e0e7416086fb0d5e20f467e86b90d660954174849f0d7237547eb8abd07aa21647dc8429084e068c0d081cd07f620a483c90f484ab37540b2813f02021b741af857f0422068c0e6825515de2d84198917085830e741cf84f7029e0df40ca819108f614dc4f286e110b620f442e914705820ba47eb8abd1092136494383d510b218bc30f83bd094211fc03881cb07f620a42e990f49093158c1eac7db0b662fd2160c19517ce0464089839f073a1b8442d9147107a0df429b86e705821364888928708ca2f9c7eb86dd0232044c30481650092216442487e106a608443a1903b0afe068c33a91e307aa))) (q (q (ReplayFast.packedGroup 6 0x8cc186800b047a02442ac839507320f2c15085f921421ebc00082310b5e23e41af85f32062117c20b83d6847b156411e8197061b08cc0c382a10f7108f61cc8233089a02440b2873724b108ce002854d0542156408b850f0a0208cc2fc83d3082e10343f384cc846708cc15080050ab2045c280850f01120f4c20784191d6643a48ed42338ab20c340cb82a1000a156408b85150a2e024423a8449067608f411985e90b860c4c09c90d286770e64544850102f633f417684e3067610ec0368ee2869b145428b806d07c50c3615080050ab2045c21685150a2e14042a6837f031e178c2278475061a13042bf430d8a9a143c18642f186f61bac367868f20f50b8e81390450485092e5368b8d07fe3022002c4590009026e1e88d0b0741001604d80910ab2001432a86b9066a092c88791fb1dad092e00282f11dba0224236841908a2156404d80910caa0cd4125803b0362439c15a923f09a5092e2ac809b0122001432a833505e20224236854d0486092c1a9834d032e063c87482e30b621f5c34d42f18ab2026c04880050caa048c17880130852170c19a82378bd20e4411b430d89c61332178c09b012203ba0efce811d16077c74242b58702166a124c54d0bee16bc2d58dff22c20cd4214813907b601cc186907a84830dec3fb4005800a026c091846d0896074e0139258800b09248268829049241d4826809b012215342ac82b5000a3b9429b824108aa16541d581d308fa04e426b41d387f60cd41c886d0800b026c124800507a2074a15ac24920ea41342a68091056a31cc1788ee4856b0924826809b012215342ac80050d36091c1a6820f0742199c27d83d90bb205ec27f84cd08ea1064077424981361ba40e9c1230db503a67458e2501d239920ddc2ed08e9044e29f83f681370a8408981bb013608f400990ad1fc2413488485c881370e540dd82a1022641d415a855903a6065c000854d02ce303c0c7809b06be04bc0d782b883a70a84089904d221241d415a824908aa13ba0ddc1650542044c8269109056a02440dd823d09de3dec0e9842b24b113be048839903b506ee2a682a109de09248268cfd151206ea277c2a120ea41340028c7305e314dc129849908fa207a089c54d056a02442ac86e90702408c38a81130cb6164417884ef03621b2c00990ad01220e643d746cb8122196c2a683810e2a16442ac82b50dd20bc427781b1235609242d885590732065c172811d0bc513be277819685e3196c048854d07021c542c886e9056a05941af8777047a02cc178839921261afc17242f18122408c2a683810e2a1b2c37482b902f2112c1784777856a1ba41c0816506be02441508cfd0a9a1c5413487b8856b08c4106820f069a0d4c15080910ab20c7c15a8777243a065a3bbc5e30732440a18fc5c320463dea15ac20f05420ad433383d90bb20d341a9831f0a9a08c404883350eee43ca3dcc2ed05d11dde3d7906103b51b6e2259258856b024411882a12046156423a8335056a106c0ed42b5866a1eba00cc1c9056a00641af463f876a1caa273c54f0e1e135a00fc37d0536406c18c801f039210a20fcc29b063207240fc44d185363d6a22fc0671fb9048e027812308bb182450240918f7202442ac880108b70a6c1ce801107960df4105819708b611b4395849b08fa138c176905d062a134222dc64f05360e74008854d06fa082c013835f08ba1cac32c901b020e038c15a863f24b22a2422d83fd1c12202215ac2b50396139a22ec37d0416009c1af864f0a9a14dc23e9259151210ac36d80e308be0ff422e81a31c12041c40483e30eed20267ee929b09ad1b6e14d901b0cc60684370885b09d51a9e0e4831889a31534268863f0d4e09a436d83d9099d20061fc80908f730244311c29b076a29121dcc6e707710c161828622877314bc06941d7a4521ee2048c559012211b41dc872b0dce0e741cf83cb08fa138c176852f20ba034c0eb842d0fca065c54484b921ce31a23f2c4e308fa4174176846d07a604d40d287e507821f9c20f45c189a6095436186430b810ee638e86e90122119423683d30a9a0e5c1ce839f0ab20f2c23e84e305da417434781d70e1e045c942842b201216441dc83bf18d21f9e85884a08fcb106c89183fa8137444c09785e3085a026a3dcc5f30f1b16a43c643d787ae174c2694765a1ce418c15692428c5f153c5314081810218bc00543b9a1f20ee4873468f830e1d92317c18705d902463178089073e009c2ac854d089a1a3c39285f908ea278c2998091017a0bc40128069073a31a2347c62f08a61534044839f0ab20e743dc872b0d1e1f9493b80690a711f962ac872b073a061c83d92230a711ee6013871f240231523b2c00b104648d4033903124ee41148be473b8e66488c83d4689981e48242f1462f811215341cf8559073a1ee438f87250e761a4c34284690a7207b439985c308c63a846078689085a13642b187db1f123e3489b87330ab2065c54490df0cbe01b426b86c30eca18bc5468c330f611ee63578c548f632b4c3a38b5c8f07158c2b084df0a7a2f223b6c06100ca45d209cc13908511d96330921f1e522b4a369c6cf00e11a262a684631d4214240eb84ce8853303c0cb819902ee04c6098877683eb2cac7958a9883b71b4c0ed81e903ea3b9a0f5c689085238cc0f58f0e8e9b42c425341db83b6) (ReplayFast.packedGroup 6 0x116a0bbc1370daa1182019c0050ab20fe4019871d08b50206027845d227d00ce00285590c461caa002c08103d600cc002929d13f205dc11b92c682ef0014019902d03d64a7404089f904aa32a423e82a10abe1f6c7c481bb131626bc1bc8f3b046603341bd819b03ae0e82040c03308da001401982a103d60dfc1d08249205a4a742b381e1065215440c89207258e158c3ee818f1046020413c8177058109e64fd8dd712ed063e96385630fbe1d840c78121059609e44d742cba4da2762124c03303d64a740028191240e156412481370d7227e44d783770583114c1604249806607ac1508f40826b3e3c09a41eb83d600cc824821483d70014019902d03d61c7c4fc8255046e092212ac469252109260028033258e1c7c0f589f9049232a42af87db1f1206ec321898b06f208bc79d8121019a3e2461986c321a60de41ce87330f4109260f580330e3e40b400289f70a3e08cc11ed2c713f208de82f898a846713dc4e341f7931e49244e541eb83d604dc17680330aa206440f5839d181e04dc002871f13f2481c963873b06461b0c79489ae83d700cc236837f03c200cc19a80890a71079e36189b482ef0dcc0bb41e1a36207820ddce77235e0ddc4bd415593e227dc3c089ba80e702440aa837906ea26ca02dc1f71ddd00ce02d85c306f615641e5803308fa075c1d08073068606ea039c1d70b86153439990a124461cdc03984d68377170c1e581e1032e14c4544810d063e045c1a681ba83af170c2a6873321960c2c26b4073862e04dc91a405b8a9a016c2ac83cb006611f411b84e320ba01cc32a81e70a621db437c407388fa00cc2ac83cb00b6001411b84e320ba0bb41c8830f066a208c0eb923f00e626ba0ebc2ed09c60f4c2a6871703ae0ad41df86bf0492107a0edc9c52492262202dc54d073200cc11e805b09b211f4176905d03ce1db487490e7224600f43a681da83cf07ac11987ae80b7079c8958f131e9607a402d8f6c83cf07ac20b8e471e26079c7a54249a1d2129a11ec0330bf202240f54237804e1dec17442338ba63be2019c559006611f41e582330e561b9c3bd847505da138c7ef905c8467170c2a6873314c6177483384e683af153c2fc922909c617cc2d7878d0b520efc2d58245094e42fc1069092826b45e44d440338ab20e741cf854d006604d463483fb011208cc891413587961cac1dc842d0a5e1b9c1cb839d073e17e474b82ed0d1e04d43f28196806715341cb839d073e00cc634808903ae08ce271876c806715342fc92290be60bb4271868d0f1a0efc2d58033094d078660790b90d11075e89190ad03ae0fea0bbc377134d05562498090821b1bb43f84091931225ec1ae898e800b05dc23481e1000a0a6c091809106fa449c0bb820b0ab208cc0cb814f066a0434002815502ed053e893837d0536082c652809b09fa469c0ea814f095643bc236802683fb406c329837d0536082c119801f043e0cd433e8d0a83df07f40f78ef684671fdc6b2833482ef024400291270536082c2ac817703c2065c112d15f017e1a5a0f0c3f90009073e105920f03c105de002829b06fa05dc07181e1039d07ce0f98c248173082c120837d05360d7c02c80b9020e16d421841e184161a1c38841cf82ee001414d8123012215640e9820b06fa0d7c07280e301ba449c14d8197039e02e419a8c1b0485074e14d867d044a31346e781fd1ab1073e893820b00b2116408341a78a9a449c1be829b0416026c27e91a704860ff40bc848309c6402205cc197017206642e582b3066905de00283190122449c80d85dd200a1ee209cc16500d501ce0d382f4800b001402fc4650d5d00e65f18c091b0a29ba002c09100be01cc2b38039000a04e4044906307a6498c89582548273017c2ac8039032e048c0e7813908da11340e941398ab200e40cb81cf0122017c03985670b861534091800501de11b40bb81390d1609242ea85d308c641ec284812109b2158c03c87df1c52386c3b081e102b9073e048805f00e6159c01c81cf09161ee20e7c5590072065c048800500be01cc2b385c3024603bc08b847502ee05e42878139082e10342514139846e07aa09ac5370dce0f4c2a6841709721aec12a4073826a00e4039800b0fda024402f800b0246073c1bd83a102720bb20e7d1b1066a07ac47c87ae80e704d41e985590072065c002928500e644ac37c806104a904e6033830305c608e493b4135804e156401c819700be048c09a808900e7156402f8091000a03bc0e7837b085204e41d083db00e6432c86941cf866a170c3254135889a496201cc03908da00e4816809100be06440448135030e154439d8005235a4a5c119856708a641ec361823d00f2073a119c191252e024402f8135030e1544066803906fe0e840918005235a3d04229907b05e21b5c119821f0f061a643f0878d0eae02743fc423d936a0dcc1bb8b34839f2d749478bb4826b0dfc2a8818f026a303c0e7805f01223d04090803907420ca40c88005235a11b43eb92970f061f7c3b082cb04f208f416ac4df16790b2e70f823d80f20572119c6cf0dae0c1201cc039030e1ee2040c1af05960b548d983e680730dfc0028559022e140421685e308ea020401c803d23b502060028559022e024402f847506fe10b42f1850101de17ec402405f846608f4044805f01010c361eb85f2847b)) (q (ReplayFast.packedGroup 6 0x6920ffc005134103a607481ff047b49cc5ae41ff81d20014022851d0a7a15843ee8f8f03cf2d6c8c68adc8367158c3ee87590365069e4ca87d9139103a600280450a3a49cc0d380e903fe079c11e846d1c3d08f628e85db0fba1d64236819105a6137c57e41e78a9a4b1c4fc83d308fa0ddc0f384cc83ff03a4939804503fd03a60d392730a3a0b5411e874708fa03a4569905d06ee079a16ac1a724e60014022851d0ac61f843ab82d50e8e11b453f91b5051602ac2e38aaa85ab158c3ee8f8f0fb600140228ca903ae26843ec86011319069e939804509b2069c0ffc1910ac61f743ac80050a3a07fc16a82db211a46d453842d58ac61f743ac851d045e0b4e8468269a36a29b2131c7591b0a2872117ca1d01f62c7a0ffc005034906ce61f87d912e9069e26c851d000a158c0d987470fc21d5c2718aa9034e29fa0d9d10509b2158c3ee8f8f24e6001402281b303ad07de4fb918d1329075e4fd918d134906ce26c85630fb6138c01382c11316112403941a5934227dc031897283372b348c68a7c825f0f4c03940fd89be2ab2074c4df155102e635f811d036501c6308861515010116022807105aa197470f83770a7a02e4392852f1f86186c2c386ff0d66182481692b90dce14742ac8561136a1f7436187c3025e03f2038c0b90e4a1974373851d0ac61f743e180e900e2064424a8ee518e6182430d858703360b0409784210dae10dc0fb874701562a0a0cdc0b90e4a01c4772851d01d231cc30485630fba1f0c79486c3025f1b9c16080910842142421b8499086901c607480b90e4a011432e8559000a031c2978fc300e203fc4fc83a5062101c62ac80b90e4a14bc37f86b31f86189430d8071257203a400286e70a3a3ca436180fd8a9a0f6483d819702ce0dfc097813701a60ae4216868281d3158c3ee87c30fb602e4392865d0dce147407481650a6e1254772860901fa26cc56f80d30156494207ec0b90e4a3b9430484950322147429b81650dce034c048842100e610dc4bd80ab14e503a62b187dd0f8602e4392851d000a0c3c0638c7d0a5e0ee43268fc28173011417440918dce0b04216852f02ca04341ec83db034203f2022c46d01d214f400283d30a3a15843ed8073008a024405c831e812300140d280050322031c022819b061e08ba022c3d301d2147429e85610fb601cc00286e703fe0c7c0b28537008a136423e82ed0c1a0ee4086905d085a085c13486a8808b14741e980e90a7a15843ed80730cba0244002804503ae2a2a0d2c4d9034901ce7c48f8d0a9a42ec91980731865075e28e853d0ac2153409d81d714e504ee29e85610fb63e342a690bb201648cc039c50f0f4d011628e80e90a7a15843f087570fb63e2400283d30cba1b9c1bb835d1e523254361864300e61d1c18f8a7d02ca14dc055828b01ea0334271804480e714f42b087db1f1a01cc04880cd027648ca0ffc00509c606920cdc51d01d20ddc7948c950d86190c27183d320ba134c0c38ea081d3001432e851d03fe1974074800507a6153428e856304c627e40cd8b5915be0c4c14b861501563b946399169029d066e28e87470335098e32e80e9000a064407f80c7045f138c73940e9800a197428e80e903ff13644fc87b1034b11f482e82ed0a5e1b9c0b3837f025e04dc1dc810d085a085c0d2835f07820c146ab82d3094103a600283d30a9a197428e856301d226cc5ac8adf03af0a5c30a80ab03fe1012074c65d01d2158c00283d30a9a14740cd837503ae08ba0cdc7e10e86263c5678a830616066c30a80ab03ff190c0a740e98ac61f743ac80050cba14740c880ff13f2031c0748adf211a28ca074c5630fc21d5c18580f505b2033403a839f073a098c731841703fe03a218fc51d0a7a15843ee8759063e0d74539821d13fd0c7e53e8c3f14110c4e5488adf146614fc10e43119cd60a2c590430f861e02a40558a10861f26444b340ff81fe25dc05689a486170a2c1498b1c860b14bc3f142f59516492459942f1a0be2ad2177c51f17c10b8e26f8bb685970a6c522422d852e08b20f5c39d03d50b060b29258856b0ad48cc427982ce0bba137c3530e9509561bd9030849316a42ff41b986e606e211bc3111ea108ce377847a807f001401f41fd8e4a1bf2008c29b002107b62a691ea83d70e7c0f641e187a2342a0dcc1290371026604c821683af048417641d387a6153417684e300ce3f6c2db84cc81fb068c27540b982ca02e202ac0fd00a906f65378b2100c62f8a0ddc7d1231a185c279914c834f0a2c05585c6833718541468674829f1f748df87e081733b9463985370b62043431d40458a9a1aec2e040379b0217ca019c1bd008a0104129401f806e09ba002c00500660a6c1be83a10416156400f822507f2065a00fc0050066156414d837d0742007c0a783cb03fa486c06e80e308da009c05c414f800a00cc00f855907960a6c1be83a10416196490d81971b5616140a78334803f0014019855903360f2c1be820b0fee007c14d83a1039e49a406e80e303a602e20cdc005006615641e5829b06fa0e8410581bb01ca0374071819703361b448d385cb034e009a0ddc033000a3f2c2a6855907960a6c1be83a10416406c18c866303363594802874f101a41ea0cdc033000a0a6c1be8ea28033082c00c418f939220cc4b540338066001438f85592436) (q (ReplayFast.packedGroup 6 0x69634e8bf2825f2d745fa809186ea1782039c5212491011603c832f02b9010e022804300e606940484073845e010e0398ab5025e001402180730a7e44145ee8b0517c64b244018be0825f01cc55a807305c6010c2ac812f0ac5060653b836702e604241a241019406321c5494043808a0c7c021809180e62f8a029c4f50ac5010e29e804303220872021c045063e01cc5f18091008a441490b807300860bbc029860d0669014e0489105008a01cc002804305de31cc3569217053e159c029898314ee2a4c14a810080a701140b280911dca189490b837d053e1b9c029835300e606043ed82d30ac5060630d853d03020112021c53d012201148829217053e01cc2b087db1f1a3e240218ee50c360f6455a40438a7a15843ed8f8d220a0014048866900e6011412681ff0fb6001402280730cb22ad47c48f8d053e0df484f850b0422084c02141819f1a060216aca55190e2dc2048c045063e01cc5f18091045f064429e821d800a01cc4ef8b05239a2952048c045063e01cc5f180730e4a14f404887db1f1a00143348045049a08740ffcab5204207fa10ec7db00e6011455a829f07c507fe5cd88ff06d22bb2048c2ef0ac101ce0398045012206962a88c2b076a13247e580e50982131c39a839f050503d63d98d85133d024610e81a503fe024407a8a6f022f02ac28e91cd187e13cc3b487c5086e185460240f5815614742ac853d0bb647343ee87e10f861d5c3a183a514d102460ff8091034a00145908005018e0114039851d0ab2176c3ee87590f862c6c50e80a90d4603d421b833708423254321822e81eb18242ed87e10eae1f743ac851d0ab202a43518dcb066e3254321866d01ea03e40668151022e14047e1839f18b507fe0ff851d13f214f42b087dd0eb230fc4b9422f81ca045a0dec0ab05e229ac73c8297257d02460398191000a06f429e8090834b069410ec19100e506960d28073008a156414f87250caa0a7c0b3852f021a0f5c8a241d792ca321c4c941a5800a14740de853d01fe11b43c187dd0eb23e3c0d2813b231a29c20dec51d0ac21f743ac81a50fa230fc53641a5834a0b6c4fc41a5845e06920ddcd85163d02460de8c0880e7075c04880730ab2087416a80ab03762b4216ac005012229fa0ebc98b012314fc28e80910ac21f843a187570fba1f0c039854f008a15643e981d70756011400280730a7e14742b087db1f1a40841da8af2843b200c0cb41d78a9e1f4c28e853f0ac20ed41ca409180e614fc28e85610fb63e3481081ff043a1f444fb8803238225aa039c073069a0f3a039c1d70fc21d0c3ab87dd0f8601cc28e855905aa0eac002809114fd0b5603980911595075e4c58091812201cc00281d70fba1f843a187570f8614742ac82d516420eae05583a58c2a0a5c21b80f5064f19d421080cd0c86045a16ac7e10eae328c58e41d78ab204be3ed812f08e90246039910503ae147404889f883af1f747c787db1f123e34002855903ae48cc4cd91af1866048406686430d86045c22490d280e714741df851d220a1f740398f8f064e1c9429b8fc3131618243e1816505aa001453f4327800a0eaa0fbc53d14fe1f645684073a20a1f6c7c6853f20421f743e18165000a147402281f700e614dc3928fc30c120e941938af705ab02ac16a8436864f1c9429b8fc30c36189490b86e7053e0df429f87db1f1a0594029835303031c9414f837d0b0e0f5c32986d7064e09fc0908180874b1c9429b8fc30c360f6a021c1cb0392010a039c1f7220a001403983a487f342dc55043a58fba3e3c3f08757074a328c5914073808a01cc3ed43e3873a16ca039c29f06fa427c1ad8f891f1a142c298816500e611b496641f7a20a1f6c7c6853f204207dc4fc87250a6e3f0c30d804507b7485c14f87db1f1a3e241ecc50b07af1c9495c858703960cd20fbc045053e0df43ee8f8f0fb63e247c6800503ee075c2d9850b235e427c0e581c90c860844109839d008711f429881a3026205ec01280430cbe476c83691b9201d0f4e4b580ab14290efe62f853f077d0f3e28e83be8783073413f43bf8ac214f45694019800200621dccc3f16350eae568918d14fd0e968c68b20872f321c61f8ae8872b1f6c7c6902117590e466438c3f15cd0d3629f8c5e8677321c61f8aea863f153c3e9431386660042178c61522b10b5621083b88277207461f8b22813314bc1dc810d01310246048813a808b01145a182d5008a0bc4189851b05de16745f143138622277c0c88ab50d9a2f72178c04505e249cc5f142f1808a0b54188819106260b8e17882e2862701144ef8ab5239231ba188c52114a90b5602282d513be06443a38ab486170f3c01442d585aa1534002804506162f8c4ef8b050622163c5f0431197ba0c3e65c8a5486170d745ee42d5a4e601145f182d5008a0c2c02282d5061e3cac174430f808a277a185c2e320be0ba60c88ab485ab0114002927313be2f8c5828a550a7a4732169d05f05c503a65928c87144d011602280e905aa0b4c0558b5b037714740dd42d385aa03a4002804505a626c216ac0e9000a2b72074c51d008a03a416a874705d246d4185819115a10c2e02280e905aa0ba48da8c030d5629b2174c2d5000a0ba458f4305832229fa174c2e9032214743a38a7e85d328746648b1a85ab00140ff89f705a71f4429f898b0322) (ReplayFast.packedGroup 6 0x163a09ac13b062604d20d7cf8f0eb236ca0c7c6e90efa08341c382ad02ce45cc0d881af075a04b46808445067d04d609d8039066603ec3f5813503ae1ab40c887ef0a3a136c29d855f0fba3e3c0c7898922da26320ebc3870dd20ab40b2835f041a45cc19992430752177c057806d1ff504d601c813b01f604d438e9163082104d601c83330fd6147426d853b0abe1f747c782ad0dd2063c0eb877d026a08c416f86ad13ee30ec30f86f0826b0ccc4b9851d09b614ec2af87dd026a27da0ebce1312c5063e29d851d0bc2024419b89b113e626b209dc0390a3a010c09781190dd207e44f280cd0a76136c2af87db1f1a323c0c7412f808604644f2851d032204ba08cc0fb00720464882412f931602444d741198aae163c28e853b09b6157c3ee8f8f0eb204644b489bd0f6649cc4dc4119a30225ca07dc04313c902ce1a382c4807302cc01c8043001e03ec4fc84db0a3a14ec2ae87e10eae328c59040ff865e046207dc0ff008600e400789f9025e147429d84db0abe1f7c3b08045176a010c007853b09b6157c3f087570626484407d40ff808600e400789f9025e147429d84db180a2e3c3c08c090dce03fa097c51d025e14ec26d855f0fbe1d84022813b17690116094804482770c4c0c887b0825f0a8424a853b09b6157c3ee8f8f18122e3c1b286f70c120f4407fc0ff176a492408bc19115a503fe29d84db0abe1f6c7c6819115a604bc64780cd03f100e602189f9007203fc5378117164103fe07f81ff0276298451084db0db104ee0eb92b9027507fe537851d0676075e3ac87dd0ce22fd207dc07901f20a641478b58807300e428e89f9007e136c29d855d0fc21d5c03c8a6f180a02a42e84039a05a14744fc803f09b614ec2ae87dd0eb200e2059c0fb0322075c0598043001e147410e85db0fc21d5c13440b38586010c0eb80b3001e176c3ed8f890fc21d5c28e821d03fe1b9c007821d042a07e406684971595085610e821515190b0e021800f03ae176c3f087570166147410e8495032209a66518a7e83ef1b1c25d40b3832202ca0e7ca730fa22a3a059c51d0086003c10e84db03ee06440eb8043001e02cc28e821d0ab21cac10a8a8d05360df40e78d4b159508561ae8aca8167075c021800f0a3a14f426d855f0fb63e24463821d042a2a94189820b06fa0a843ee8f8f02ca14745688a9906ca1bdc30484070cfa02cc0fc835f01c6121210ac51d001e136c10e853d0abe1f6c7c481ff05422a3479486c304d20ccc2b382150eca02ba134c4db043a2a3429e855f0fb63e241bb870d15a21f747c78a9906ca0b0c37a41d78086003c28e821d031d069e189897c831f06444c540fb81f60b6c0c79105034e075c0d3851d0a7a136c2af87e10eae328c50e41d78a3a14f426d855f0fb63e2446391cd15e6136c28e853d0abe47343ee87591b960424340834515cd069e28e853d09b6157c3ed8f89118e1f744b987590dce136c29e85ed187e264c4ca8333055a1df495c86bd24320b7c3018fe681f70b6c28e853d09b6157c3ed8f89118e063c02181a701f6075a125c1bd143d075e0c78a6d0a7a1f4450e41a584d2287207dc51d0a7a136c2af87db1f12231c07d91cd034a2bd20d3c51d0abe1f743ac81a70366075c4b2823f1345063e0c7910506fe059c021824b0416126c171c0e5069630aa16ed01b020e13440e5862084970b6c16e853d09b614742ad87db1f12231c1258bad06ba2cd2125d10505b60b740c7824b0a3a0b8c534835d145d0b8e29e84db0a3a156c3ee87591b961a040848345170e0d74595424b8a3a092c105829b24f214f426d831305c5092e4f8835d135d063e16d853d09b614742ad87db1f12231c3ee82dd220a092c190829b031e0bc41b48a4885e30a6c29e851d0ab61f6c7c488c70fba2eb430882f086431474190834d01f62ebc1ae8b36869b2eb41ae8a22864327141ae89a684970b6c16e910506fe092c19042f19f1e14f428e86f7066e1c3432183a684970c4c14d82f10ab21cac12581cf069a352c535434d8a7a28f43c08a6886430b6c16e832105e10b0e2ad87df0ec21f843c28079051e057c19883570586096c10043218a7a136c28e855b064228bc1ae8c03104229a2190c7dd0eb21f6c7c4853d0d4603ec19b870d180619145ad42f18a7a136c28e855b0fba0bc414d8313064225c44ba878112d10bc629e84db0a3a156c3ee834d13ee08fc178434d92e20d744b342dda05a0b6c16e853d09b614742ad87db1f120d343ed8f89118e291c1b4c7db1f12231c07d8bb2869b231c4e342dda20a059c2ac82dd041609041a68627043e07540e58106869b082c15081670cfa134480d83010d0a1952125c4db0a3a03ec12543218bda20cc4de42dd8a7a0b6c26d851d0ab61f74150910506fe0d3416e8321145e01e41478f37225638a2190c2a10a7a136c2ad87dd069a0dfc1ce853d09b6156c3ef8761145e01e41478413019a444c090815d066228f4938821485bb0a8429e84db0a3a156c3ee87db1f120d343ac86a31b9603ec19b81090e16092c3618333055a159c10a832113020b721a6c2f1066627dc09a897285e3136c29e82e392e617b44dd42db8086279401f853d14be473458642d3a2b61f6a117cedb073a3b1a10ec3790bc107fe4638aa4825f04bc56941a58a3a069433887dd0eb230fc1c8823f163d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2074c0af01ea00dc02180e9149e280c09a851b0f6904d638e80911f96289a080c651071d03a629080af01ea00dc021871d179e00e43ee8759020202447e580e8825f49cc07a40afa52e03d41c386e9006e010c23d80390fba3e3c882816702560ab43be812f026a295c0148a1701f604648b9820d023a1afc09683ad015d04d633482ad06661d6461d819b055a059c1c3818f01f604648b9810902e2027435f869b075a0e7c4cb412f855a0ccc94b812f24e6294a097c75918762f7c3f5819a82574a5c0218037026a11ea07ac0f5036503fe26d853d06e61b1c0e784ed138503d607a8191008600dc07f8bcf09b614f409584ed0a42073c521412b806e00e43ed8f89118e2e6207fc12f01ea06c40a78191006e0c4401b837f02ce1b9c09a8333055a1df490c86bd0c060b7c11c8fe681eb00dc02180f5179e00dc26d853d01fe13b409581cf153903fe10e803905a62a7207ac1b101fe060426d803701ea076c01b8ab4830306ec07fc1b1029e00dc09781bd062203fc10e80390fb61f747c4875907c204045428313030106f65598a530a4208720d8c1bd03624a5a0dec1bd036306440d841bd808600dc0a7847b00721f6c7c488c70fba3e3c3ac81bd14862e6c5cb881d0faa1edc1f0809d15da18242038b2c837b00dc0a7804308f600e43ee87590fb63e240de8a5717be321c0cd83e116e60c4c5a241bd806e00e43ee8f8f0fb63e240de83e1005200e43ee813506660ab458280111876289a0dec75914a6321c11f8b6e836300dc02181b10a3e487c2b58bd0836300dc0a781b1037a0874559821d006e00e43ed8f8907c22a1455b87dd1f1e00a453b88c7153a1f843ab853d0626260c549836501ae182433e81f903d3033424b41bd8086003c0d8d297006e06f4097414f806e2f8c0a781910361079e3e38a9e8363053c0d88043006e003c26d92b903ce04ac549873f153904ae0958b9883cf03d455a81db824e03543b98b7113be075e3b08840839f231c09481f683630f540d841bd843a2ad20ddc043001d06c60d881b3806e2f8a0d8c14f006e010c007821d05d1053e01b8311029d06964e080a715d9066e583908d13c1053e01b812f026a4ae409a8a5500721f743ed8f8917c6231c5f0823f173104d601c87dd0eb20b52097c043006e2f3a07fca59043a280a03ac2a700e901c61449238807314ec34a403780e2064401c80710aae163c28e8039006e01c42ab812f026a136c29d855d0fba49cc02180ff029e03947e58c2b09920e741cf822305060d4c7f6831a829f00dc01c927300e2155c09781350a76147426d855d0fba3e3c063863d029e47348c681bc829f3e3c3ac81e70376069204ac5f1012a085c693833e81ff18f40638f8f0eb2147407f824b0fa2098a09ac0430b1e11ea097c03900e206c401c80711bb201c40c8851d006e00fc26d853b0aba1f743ac812f145e36145ad412f807200dc038812f026a053c28e803f09b614ec2ae81558fbe1d840228a46829f1ba43be80fb041e1afc35b8580826b49cc28e803f09b614ec2ae87dd1f1e29a45368f97147904be01c92730a3a00dc01f84db0a7615743ee875901523614601829300f20b6208cc18f0666447207dc18f066643da038c0370072156408c81db0a3a010c23d84db0a7615743ee8f8f0f861f6c3e680fb0072154c097819b00e204d40e7866509921b0c0aa8a8101560a5c0a741558a761f4453f413580e2154c28e84db0a7615743f087430fba1f0c3ed87cd07020a4c33a86430e321b0c09a8a810156053e21b814f09f20f2425b4135a36a29fa097c51d09b614ec2ae87dd0f1217841a08337025e08b44f98b1e825f1f843ab8ca3163503ee01c80fb0ab204663f7819681f700e407d81190ea2004208cc0fb00724414939811915a200e4882804324e603ec08c851d007e136c29d855d0fc21d0c3ee8f8f15961844378812f05262a32097c6ad03ae154c1c084050cee190c8cc8719073a0e7c2c58d430c6e46dc78281e91e41046628e803f09b614ec2ae87dd1f1e1f6c7c68ceb0bc20cdc5ad851d13e61bd417a86ad03ad03ee882816500720e04374804301f6082c14d818b0cca209426440fba4e603ec568851d007e136c29d855d0fba3e3c5658f9703e903ee28e803f09b614ec2ae87db1f1a33ac2f0833716b627cc5ab40f5855a046c3648cfc806f046401b8039025e389c0c8803901f6136c29d92730a3a157c3ee8f8f0eb206cc4b280f5134504be01c8119006e03ec713851d09b614ec2af87dd1f1e25e401c92730a3a136c29d855f0fba3e3c2f0833701861bdc4fb4119823200e402189e50fde14ec939815481ff0e5c64382210f6d00de09a8037025d01d61b780fe806f00e40218037032214744f284db0a76157c3ed8f8d00ea0b2c30340758122262a01bc039220a376401c8e27008600e493991050a3a279426d853b0abe1f7c3b087dd1f1e1f6c3cd8215025200dc4cb86c3065e07fc17e4037873e279410a8129101e155c1c0832f02b605740848075073a31a49148036842b25ac4e487b3138907fe0e089ae83b749cc01c412f826a00e409780fb03fe08c40c884db0a3a1de410a81da84630a6c19a8324842b147429d84db0abe1f747c7821512fa3e5c4c6421589b614ec28e85e124920cdc4f989c883ff00e46ec91048363155c2c7413b8aa6) (ReplayFast.packedGroup 6 0x331c0cb414b9fc60e641cf8ec88093005c0a5804882ab017c021414b802e07d4882405d8a3e148450640459656005c0038559032e01143148a8d16b6147c02e8add054200fc3168cf9252608745ae405d8c522d6c28f805d166a0ab4199814b104e12ca0a5c37b1d1e08f202ec51f00b901160039105008a2a345ab8b5b0a7e4b246638adc808b15640cb833d0f1e1af43eb873102360e747c34017808a005c5954119946628b450887ab1461005e022801701ea005c10a814b0232064401f814b0ac61f745ae8a2f01fe2cd4156833318761fec5ad4119823226ba0a5c4db169504660c885630fba1d64067ca2f23a22b7200bc0070aae15642dc8215002e0644067851f00721f743ac8f8f039e28ba067c5570b722d6a04ac6c716c9011604a804502320644003840b171a00fc003840b019e1f747c78759039e28f2067c0390ce2147c51f40958232155c02281670ab2064404a8993240e001c2dc89bd24e626e4014882f0f8e0d0c0ed40958322001c02281190aae059c2ac85b902960d0c00b853b09b60254067414ba4e604620a3c147147d025629d851f00721f743ac8f8f012a1ab40a388bf103a1edc084809d02e5051e50992c91475046602280fb03222e3c5c3835d0a4228f207dc46901e9033e51f91cf15d1025683287e9142501f611a815102963a7a035c3fb226631a2026ce011c66051c6fc404580d601340c880450aae001c2dc803f240e00e43ee8f8f0eb2155c3748167103609e44b980cb13ed0116035804d0aae1ba40b3800700fa02540678007007e155c2dc84db0ce21f7c3b080451765033e0c880070aae16e4536407d8a3e01340358007007e136c29d855f0fba1d647c781cf00d6013400385570dd2059c03e8095823203ec247881a80fb00fc29d851f09b6157c0c8815480d7013404a807d03221c7400389f7240e195c2ac806b002e00e43ee87591f1e033c0e7c81d117e1fa43db809d02121ab40b9c6090405033e4b2802912e101f604a804d03221c742ac807d002e136c0b984db0322001c32b85570dd2059c28f80390fba1d647c7881b04f2033c065c81d0f6e02743b74095809a1ba40b380cb132e196c0e783330129073e0268657071a0bca04ac0950ef6010a0b9c43f03f5033e50e830b14d102562ec838d02ce025203ec6e9039d0136026807d019e06444b980070c52486430482eb14d1045630482ea819f07fc067410b8d8e271a067c07d02ce06440038559019e0d0c00b40cf89b647f404740b192e225d40148964811f0f84534407d832229ba026c0f508d208541108215042e148402686bd24321f5c3048023182e1f743ac878900fa0d9c10491d102e627d4084828d045206a41ce82e480fb1af47d38b20809b148410a821708f6305c3ee87591f1e1f7c3b0820f04461f843de87570a761554217816102ce3024371836b103a22fc37a86f7013a00b4084810b0d5a182430584652426009c1d983c5078610f440d8741022a11dc88f808f0f46108c3a480b1019e0b5c026873d00fa244a067c29311b22bfc39e80cf0ff9088e4fa8c0706d622fc37a81090d5a11c40228bb0841f083c8e8802913e9085e10b87d709b6008a110c22106ee148411186bd0fae3e9c01184db1cee191458d422386ee14f4372852102c211ec10b8e771e52157c32386490c8a1b143ee8f8f18060dac0a486f5060e1f2a110c3770a7a14841108e77239e19144f8422188ca47344e7421789b611ea10ac1670685083e29d89fb09b6473a01bc03716e5045687f8115020a4322035c16700d508361068cf4840709e490941ff88d2001a0fdcb1f23a229b20fbc0ff176507d61de804283b700e400b41cfa3f2001a0e2c4df0ac506f6153836f0add06ee8cb91430d3106ce0e2825f0b7e080a0d8c047078d067e53d81ab152d05c60b88be6833b0ccc1568ee10be6168c2e9841483370944414418f878a04b20c5ce611e790606093849c82e313745df414fa32a4152019c537232600ca09ac35305621682097c30d0bf104ae0ce819f0f3d026e1b5861c8103082c1be82a10e4a15cc31585970a0a026c69b401d906e1d8a006c003234a16c4393852b0dce0df414d820b224e020424d801d032a0b3421882dd05720034851872e8253112426140e99ba20d440fd40af81a2190c3d440a381523fac7bf872c813f0ce47f5407382ca062a003c007026a01ca003c0e9032200dc07a80af00e615640218017000e136c94b80390fbe1d8402289de800f4a5c01c87dd1f1e1d6426d853b05762e6c47f8a4313821b8c0b091cf103a22fc3db87e915da027404f80a3021618242cf8407165a01e41478357019e001c39e9273100e2e5c358860b08f2108c88f40e98ab2010c094801680e704ac0218073001e136c05780f5006e14dc00782770e3a0e4c09f80e91dca3b4c24c82531d3e0bfc75783351d920afc1978b5e825701cc0c8804300e6003c094c0af006e136c55a8b9905de4922039c12b01ea053c0578043006e2f3c29d84db156a01cc09484cb173101ce5af8073146d04a60878a5481d304a40938a9c815f03a40c880ae820315e408040e981d202bc3f780f481d302bc07a8037008604bc23d82ef00721f747c787db1f1a1ba455a8091191e03345f08bdd168600a40fc8b04815f02bc07a80e9029f155c2c780f481d302bc07481359c4e)) (q (ReplayFast.packedGroup 6 0xe40148b5c8073001c01c866101221b347c687db0ac6017c8884091807219847c687db000e1d1c2908a9f00ee00a40e281a4807326bc003855900720f2c022c34313c900e601889f10c8a0602018c9f9005300e40148dd9005200c401cc0450052495c02180390122031457385f51531031601c927300862e1a048c043171900e601c8045805247c400340398052495c01c8029006300c40034039807211ec0038139220900e601c80450a76136c2b187df0ec20244964805d14fd024602284db0ac61f7c3b08ad109b601760938840808b00e44c5853f13ee4b244d04039805249cc4f8803908f62b2c29f84c9076a1b0c1fb8bac8073136c2b192731596049c26d81d70fbd00c6105829b0dd2154c35084c90cca038c0838701071616344088633006100a601487c1000d00a6003802902ce0114014801700ba02441b2851f000e0644939867f00721f743f08f8f0eae1bdc3048a69145e0a4c296842504f21194223885114950246003802902ce0244022409388ca024a048c0290322005c33f8a6c80bb00a4374801702ce001c02e877b08f5017633f8049832225ca022c34308f500a6014804500922e3428f89bb0e8e2a62014c029000a11ec29d80070dd201741b2818902ca457c05f853501ae18240fa405d800a11ec26d89f70ac61f6c7c68ad10cc22d6a014c00724e61ba4014816500ba031404881130616053e26d80b08123147c0038165135e262c04880b0818b147c0b2800713e22d5c5658f2b0ef6444202ec049000e49cc60189f715a22c7c5ad853f052e169403d8465018900ae160800e805300ac02e8029022632e42fa8a0a822729fc17d8adc805326844b982a3005101764fb8ad100ba1d1c5ad402ba4e6300c0c4847b13e2053c321802b0c5e1b0c56581131759053e58d8b57029e2b2a0c4c51f0cfe06220fac5532505053e145814e83df02ac24341db814e121a038c0710ed1074e3729152839b19048a3817a82eb1f243b3414f8cc203441ba814e81d33e040ba406180c204f2026c04d01d1071e14e8fb4835f28cc39f8a22834b1194526418994160244517418786ee1b94127409986b20262080c583020105ce0b385ce82b701145944049857601220a0c0b7041904b623e81d2823b1534409411b92f647344ff410395a614f44c591cd141503165548b6b17862f1c1b080c481df26f496489b881d30f4c52140cb8b621b02060c36103560302059c0b3044d030619582c681733fdc2b240b5816a05ea046c725242d01f6033901880bb147c2908a6c809b02a40d24043809a0aec024800700861564008829b00ba065a026c007011a013426d8077877a003a026c08d03ea01dc28f80b90a7e157c3ee8f8f0fb63e34046853502ca013415d8049053e010c2ac8cfd02360d0c007813f0bc2323c87f8337019a02d437a86ad08e613a425284a708fe0f0c0ea807c817302340fa804d057601241be80430172493c56940b9811a0594021870503b60d0c55e4077809a01dc04681f505760124021855901721c7c18f800f027e136c0938ed308e613a205cc1650c5205cc058c343001d024e26f8bc680ef0134314804315a10136026800680b7114413f404d8ab2010c0cb8cfd0236024c02d839900ee0ab41e58343027e1194044804c80b715640218093032e046c058805b09b6003a02dc4d90a5a11f48a0926b011217e402d40b1812615640218567032e046c1e58343027e119427480890a05024e2ac8043032e0aec024837d079604d41ce839f01261cac67e878f0aa6199440d848104de12aa049c78f02361af43988f86811b010c882407da2ae09fc0e6857680db37440748351076e09aa02ec20b0449016e02d81ef1fe1016e79c805b1c51013603e804c80af194c1e04043800e11a415d804901ca001c04682bb00923f2c0c882bb009230ac02b82ad011a02c402182bb00920e240b3818905360e6426d805d00ee024c201825505be12646df405d82ce0e241568c370fae0174096811d078a02e488e86390002467c40d4057808612b486b8d270ebe1b7404680b102fa0aec024824d0ab20a6c1cc80c1055e050403684db00ae119427440579d2a15ec02b40b183220aec02480e5000e0aec0248389011a0e840b380b1041607843198d650b4102c60c3808d057601241c483a10ace010c615853b095a0aec024812121ae349c3af8103018203bc88c92070abe1f743ef8f8f0ec202c4194815b021227dc0d78c770a5a3e3c3ac80cb208606ba0c3c7d7011b001c15d80491856061c04641358dd21b9c395408d873a0aec02483890ab20044046833f0e560e7c10d92190e6204d2046c2bb009200440b38559011a0ab410d872b220e09d41cf92b11a01023602184ad0576012400882af028201b41cf80110712156413d835304360232081c3530205010e0fb8043038d07de10a81c788f6008c3eb408da3e21caa02bce951ce63dd478985fd011a015c2e6877f038d01761088cf480930124022801700b9073e551802914e9017626d805d06ea472457c417383ee302202ec0070ab205cc0fd8333055a001c0e7862903ea017401c8ad10fba30ec50541fb839e49cc0ed41cf800e15640b981cf0ab2065c0fac3330de5073e0e781db954a03fc56941cf839e076c0038cc72209076e28f80390fba3e3c565802914fd073e7138ad082e7) (q (ReplayFast.packedGroup 6 0x2dc04980810121061603c811b066214dc0c2803f073e0e7470e4223803e43820c2c11b006602440d58574818303040c1c5450135030607d82a7024a0dc419690210ee61e7417c81bf0ee21e5c1fb8017066a01e40e0929f0212010c275837d011a1ab406d80c1073e040c04d80c51f161b34021410b85260a2c085417185261692095c13900ab00a407d402d86d61ecc0458855104e00b47c6812b030601540c24005800a05c20f8c00503e1088600282ce843f00145ce421d800a0db206dc00501b5086e0028aa6842f00147e24211800a26aa107c00515b508360028b52840700144f441ff800a2fe20fdc00517f907de0028bd883eb001453341e9800a2f5a0f3c0051235075e00289da83ab001459841cf800a2d8a0e3c005172907160028b92835f00145d341a5800a2ea20cfc0051755063e0028b08831300145f34181800a2fa20b9c0051561057e0028a9682ab0014562414f800a261a0a4c00515c5051e0028b6c828300144db4139800a2e02098c0051705046e0028b84823300144ce4117800a2bc208ac005162d044e0028a7a82230014581410b800a2c4a081c005162903fe0028a5081fb00144b740fb800a27aa07ac00513d903be0028b4081af001451540cf800a2d3a062c00517ed02fe0028ac6817b001456440b7800a2fea05ac00517b502c60028c00813700145ff4095800a27ba049c00516a902460028b18811f00145e04077800a2efa037c0051675017e0028afa80bb0d9c17b40198c12189c027801880a716a48754049800a2992022c005033d010e0028b50807f00148b580da806f001436f4029800a0442010c10b13f1005e35a8005808600a407d8004800f19f402e4005809200dc29e80170042001c00291cd15c900160038017000a00840248cb915cd001e00b80070009008600b80370a7a00143778049000e03bc4c94017806e14f4002851f0dde01240108017005215644b48a3b028e00fc07a8a190ac203fc50087e1146a059c3ab805e806f00140248021005226fc5208b8b19722bac003c03f09b60242002c0490042005c2ac80770a42011429e8007137a00dc8e68ae9007e001450c80ff00a62a6a003c0450a7a01dc024808f000e47345734007808a14f403b85210092008400b8559007e0a6c003806f0c6a136c04a8fa90abe270c04e8400811f01244dd40458092011203bc049004228f202fc05f03d20c62029c0e502ce0b8c18c817300be2d9a024c04900ee13640298521016214f400384db08f614b423e8093013638ba029c021000e137c2328a4a809301dc02480530162136c29e803f02aa02fa029c02109b600fc0038a5f143a0d8426f8a4b148e0a9c196808f0f2a014a024c6e700ee136405a853d016e00fc05e80070a6602fc3988048817f27948e690a8817b02dc373807709b2008429780070e62297c024c47d0092059c09b85510a3241cc21386d70da502de26d8076816b01dc058c0291c3e11940034091802e00fc14d8441182d017e10582410396110c33e805e811f00a407a8f8d0b26287452f8215020501de03b853d0bda023c02480170ac61f7c3b08c2b02422102047c02112e501de2de8029004229ba037c6e70c6a017e0cb805d82ce0e0c105840706be02f405b82b3075e1a9c0124049a20a00860c88049005203d40b280b1008600842b58a9880930084021804580522e3a018c425213500860ff802109b6017a010c02901ea05940588049002e00a407a804506ca00c40a48609004214f428f855f0fba3e3c3ed8f8d0e7e03540c881ce809301141b28031002e00a407a81490c12008429e851f0abe1f6c01480f5002e017410e8049001d017618292c903222b2a022c02901ea05940a7802901ea05941a1804480933e247c68535133648cc8d78c33019a048432186c3218621340d18131016901160c880490062003c2b58ad1002e00c401480f50322003c02180450ad629fc2b187df0ec21b643dd815e809306440244053a2821d6c85f4049805203d40b28343001e262c2b580318062017c014811709b6158c3ef876100b90116105915f017e0a6c12185b500dd00e60b280388033082c1c187f703aa006201cc64f0cb2006614e820b07061fdc0e381cb0032087c122401783fe00e40248167005201dc29e80f500a601141a18017007e28a48e68ad8802f00e42aa80770a7a00a407a8053008a0dfc024801702ce19fc26d81af145a158c3f08757011e0464518836501ae18242328027144a206c14c85c70ffa0274066919f222605040c7408f89b6011402480530072005c33f85630fba1d6401481af01ea131406740458072014c01480f50092005c0b3804512cd012601480f508d2012401480f500ee00e40b3852d0686023c26d802308f63f0c08a9110811f158c01c819100ee005c3ed87dd1f121d648c0808e809300a407a846900ee00e400b804923021d8c7c483e113e10126024803880ef00e40c8802901ea005c0b3834317ea00a433f8a6e808b19fc0224053832200e60ff805300722b2a029c0530a7a024401f803900ee031408d8a72818b00a41ae8521020627f203bc09100bd014e048803f000e01dc01c802915822a0c1de8029141e1484029846501f9024601c80c501222a32062c03900522b4a048c3e103ce20ea03bc98b007315640cb803900bf01dc00340398ad6) (ReplayFast.packedGroup 6 0x33e0ca8076815b033c5db8aa900ee2754054818d178e36143b48757086602b2067c46700ed02b67e58b3c812b065452540858536347c88785a9015901d6014813880d7028c0358110806f01d406280850e3e1c9405f80b1034a00dc098873f01bd021603a80c5012a069405f898501ea031401b8131054e06440fa8363021e0584058808506e6033c10680d306923e140b78dcb013a029c0fb85e70229034e0628037026203d4067820d009a04ca067c0b106e6021419682a7032207d41b1810f018a033c08a82a101a6081c06b816f0ec61e6c0dc80df803a060206bc115013a02a4123821703ed034e1b182a7010a02c41b980cf022a05841a481bd1f0a06a40b78dcb013a479c0fb40cf82c2029c104876a812b031495c80c5205a0252061c11303222872060c06b015606440b94095812a01d4028409582da065c0d780c501f618a404a814902221cb43b1879b24e6007404881b9031d02560958367018a18a40b6806b054e220203ac0c5018607ec95c80c1012a18a407d902d0a5e3f0c3048075038e07540e7811718de082414580ab06c21a9203ac545024a40843b9879d008601d409c40c1a5720cd4046409582fa065c939819f012a00a4060811a8187031439281fa816f0dc40b1879f040e20e2059c39d01b502b62d18106813330146198aca811f0cc409c407f8662057a037c07f0e2607640f1406b80d6075c05680fc80d702ac05380fe80bf14a4069404f960a0c3c5f0401d832203ec02a801d0dde017c6078137019a013c0bb82ed00d60dac0378221028e01ec35180a90f4901be5d287690eae01dc03d81e9015203ca035c46903e1017e027821503d203ec00e837f025606bc196806b021e022c66480630c120314095801d042a06bc5d282a7065a0d946ee810f22ba06a43b181610dc649cc236808f00be0dcc04c406b81522e943b4875700f603cc69185a6803b007410a81e8803b03ec00e80db00de028c02780b300d630fc3b487430f8a149421782970c2a20ac1938436816701bc08140a381523fd2037c01d025601bc06680e501f605f4028804301460312037c0fb025601bc027872d0ece1d841bf9113024206bc087832d255901be095801d01f649a460780cd00de07d40ff80a3041901be07d80db181e03841ce839f026e49a41c2806f0d9e1b5c31080b322360c72059c35305660914123804107cd01be09b92690aa20c8c399907a803b04ac05980b7018607ec21780fb018e0d8c35187670ec21da43ab87630a4a02a40b0871b019e171c00e846d00de023c02f81c50412074a00ec363053e11b4630808f003a0712067c71b021e03ec1b18287019e30ac072808d08da0484194815900f603b404781c518a200761b9801c819f0a1c07d837f0e4a195419480d70242056403d846d019d035e07d9113019a03cc03d82ed019f017c145806e818710bc07d80b7018e02cc29280a900aa49a460780cd01861c9495380e9050e0a3c0ed820e818714941068115051620aa05bd02d03f502ce0fa902d0e4a10bc07d8055143a031c05592a7066206ac885848681331e7c1509138810b1b9437180b080ff0214784401d82c20cb4153801d190d00b61b5807f0a8a1b940164093895e3d1203fc5451a8d01ae0628727180500b60b08611005901660878175117d015e08181ab027101460aa804f83220122026c04d073e0a7c10e404d809e0134107404f873e0a84027404d809a0e641cf8287042200a40ad81ab043218240288ee5041a0cc430b80ef0a6a073477940518422065c014815b06c206ac0c880d7014e043c198816f0ed21d9c3c587990165013602880cf0542083c108802902b606ac1cc839f050e013410692a70d223bea026c20f0052056c0d5822b009a03bc29a81cd23d101461cf8669009f036c108404d909e035a01fc195144d009606191a503ae046430a8202803f05a400f83fd009e18240b28167001201446c68a04803f0e64071826d05360a7c00f837d00ae00fc0b4835502d6059c012813d09e2413c1e5869f20ed00fe02c851702ca14141aa8ffb009e182401f800907f210741cf8c771586111c0618079184e302c197804c807f1fb401f405982ca0d544f34057803e0a7c14d826d00ae315c286851308a6133a02bc16906aa059c03392b5033a0fe4204401f84da0a6c0b281671afa0e6400f403f883a1eb4204401f883a450c204400587321c9429b8fc30c3618a430486ff00661b9c0c881650b0e0cd4080837b032a00fc00f800b211e1fb46878253061201fc02c8499091e0c0c2368d3b023a001201fc6e702ca053c0a08119042202540b1837903560d8414482090dca08a48ce8787054a3e341af8af90132003a00fc1950066064403c801f007e083c26a815a807f0a3c7028def01a2011200fc1950c5206440448223003e17bc14781df01a2055200fc01f0052050c01985370df21fb4049803f073a036c7e186ff0c36068402b820f02b607bc077403f803e00a401982230a6e1fb4049803f016e1c9413f819b00d500fe06d803f01be023405bc20f0c32056a049c537073e036c3488fc2810300a429b8191017a046c0408331030a007c3f68223016e00cc04881ab044a03440498227011a1864116c39f01b5089e1ce8399216a036a112ce8307323a0205bc03f06320e7c1ce867b0125020614c828f052a)))) (q (q (ReplayFast.packedGroup 6 0x644931804c807f1c9439380a1007d01be39380fc809b1c9c0b68051009a1c743938080809b1c9c02a8725018a0164047807f0dce1b3403c806f009a010c19a901b06323874331923080ff1c9c3928299018901c60b6805080df07e402140598e4e1c940628299007f1c9c02a803300b100b68bf881c804b035c03b8f5e804302ac723401f803e01c44f8401f93be14941b58611003e0ec407d81931315007e4ef836b1986209c7c486690e0a190c322802d007e007c4f280210dba231c01289a7244e25fa00fc02d0c8a190c4ef836b198620bc7c286110a4a05b407d81930116215495b897b0212027480d840704160a6c1be8c87003e090c4be84e105a208e201fc02d0c8a277c1b58cc3105e3e1430880fb032625ec0b6808b256e043c0d3402d93be0de4016403586e2215a002c46f01f611a401f846f01f600d403780a508da022402a806502fa065c03f8005011e387203fc46f01f611a4236803500de0294939804301a2041c2a280b501621714048406f806a11bc021846f01f603440be846d01120a3c12e8543054203ec0328c251bde065c226802a80b7151412e403588de05f40cb865908da0a7c1be805b0072022403781cb039200d414091d906b601fc2fb85ad0b560594298865f259a3a8203fc03500b600e4236808908de03ec02a808f00de07240e5806500fe0e741be8659053e0a04109835b23b211b40b28469201e14c42c380c9259a15f4065909d1d4202b203fc29f01f6485c70e8df101d64a940f54035853e016c01c846d011211bc07d8055011e01bc0b2806502fa114c06e845704e601fc0f98811006a0c5c0468dfd20f6049c23d407f8392072c14f837d02ca11b434985f7074216b42d580350a22197a037c29f0cb211bc02a807f037601ba03fc39d0a71016e23780fb08d20a7c02a846d00ca022402d807f242e1a4c0478e2d1c6207ac06c8ff31c5501fe23780c080b3015c07e803c800f04540c8804901f6001c02a805900fe03ec02b803d00d70a54081405980fe064407d8641036e451c8a782e117aa07f426c806b00b203fc25e40b3811e01e405980ff02250456062819101f603fc02a808f00f20a64059811381fa34d470e4083a156020a017c81508e90096012863d005d044621c848c821702440d5811a81ff03fc024410780ca1692082c4511ee504068118bac81ff043c03a40db9dca1c94051c0a3009a03ec08180550066031414b80570079028e0218ee50dc2082c02a804d0145017606780db021e06bc153805d01fe1c7404d40ff8e7e03fc0c4405d86c61d8c3ca872d00ba0b240f487cf020503fe7c6920d003a055207ec07f045903c6082915481870e0c105920e8183015419a40ab9c9603b471e405b88a6016a053ce471c96037c721405b8e9e016a052c28f052a083a051c6fb1a6d0286062810b052e083a01ec0a30141006601e83c70af20062051c5711ddd02867778055011e0e74774409382ae024c7a184b51e91024e258809280ff0114038c46f01f50116234803f854200fc02280c700e20e7c1cc80a300ea0cc47364071832611bc0cb8045832a0154047819500aa0a840c88071008a0a7c01f804d073201fc050908f24c601e46f440a181a2394c0a180791be101fe02682a1050e02ac0504071850e0a840b68191032a01341cc805500e201fc050c07924e602442a285a480ff065402682a102da064402a839900e2034401f829f015601fc32081b52266451c0058de71ca20544729407f807e02ac0ca804d054205b40c88055073201c4068829f011e3a0c8478e5c80e3030c060807f00f24a9472e81431c0d00fe237803f05420a1c08881e7041201e493980b50dca0ddc038819102e6058c0688c6f00aa1dc43ba81470f1249343ab87850f220cc40d5836104520aa415580f10366081410090550b32029405081c301f901c6088806b01fe0d9c03a810f035601c402e403f853e013401f82a1053e2b5c05381ad05420a7c56b80a7009a040440e8b44820318a414f8729020230fc02e87d71a9d040631482a1053e2b5c39692b915a903f6323873881eb2f745ab8c05159629a440b8c0280ef0fc403b40f38bd601da077c3f300ed03b61f7807681d3137403b40e587da01da070c3eb00ed037e1f4807681b30f9403b40d787ea01da012c6090049014e33c805281a716b40d8407b84160df41af406580f601da020d0af06450066032844900be0f7a003c16d08d2065c003807900320dec03a8363021e07a4021852501521cb43b3876102b204841479113019a181200cc2a100ea0d8c087816d02c20ca43f58655013607a402187250dca0ddc054872d03f61d8c00e90d51f12008c15e85410f3e1c340c3825924a9001e0b382a106f601d4087802902da082c120808f000e006403c80408033082c313801901b21682020c20b080e19f412284d11dba428c0208301023e37da003c62d000d016650e814900b20452010c02113c9033e0d7832d027101b603680768193068c0bd40ad8952197c064409585261ffa03bc077012a11bc5e1409580ee119c03b8195149602b45e489d5012a2f1c0c98aa90a8a2edc1ee8b3d001a2bf414b836700f223da04ac077012a064c5544095815a2f244ea80770d9a2cf406782650129033e03b89d515fa32e404a40ad80ee064c0678a4b00ee1c8405692731785) (ReplayFast.packedGroup 6 0x27c4308800b12e600dc80a8643004226ec0078c870ed21d0c01589f101e60a4433940218056002c4b9804d135e00544ef89f10d56268401b83a3007600ac4e3804d135e00544ef89f1027627dc3088037202a010c2ec81d103820cbc0118021004a014c1cc8f0c804b0e647854021805600844f84023807600ac02689af138e07044f88291006e405402185d903a200544ef813b13ee184478280531e06008600780f2801b0154006401b80f2015a00cc0390fad001e00780058112006c0258021004e0014014849f008e001c074814d0046029c625803d003241ca003c0210056391c7b680e500ca3d9c4f8839b004a19ac0824005802a003c01f80071daa337c67080ed01be035c7658ecf000a3802003c007083600ec00d802c800f006c0078e0119be3384769807701c23b2c7678007005e07b201fc01b1da500b60448cdf19c23b4c700807701ae3b2c76a80510051008e001847a802f00cc55a813b00562f7414c8079007e190c00b8b73146e0dac293802d1f2202743048407164a034412e84970a861d540248232802f04ec0118a57006e006c03c813b002d008e198803700562f7403c810f2516007614c8079073200748cd4017802e277c0158bdd0532003c13885f90112008a00bc033156a277c52a804300562f741438399005a02e48938b4302e2150c23d800f04e20ad436a85c30bf20224283801680af0a64054917f1b95012e01585f880630ee45ee401f803e27e2000c29b0416090c00084070c120df46898010803f25cc00f89f6804b0094025801b00623dac0708f7080a304440694025804a012e0188e4e804b00c4012807700363dc2012c015004a012c6e18d870b5a1622025c05700963fcc638800703b9012e025844900a1015e0188f62804b009471d8015187a17940258ff3005e4b340ee40258036035c0188f708047015c01280e10045009671080df1c49008601080251eda03bc7ae40579e66388c0728f2e803300bc09440058032001202ac7230009014602f8004801b0034002404d869e0012024c3cd0009011627280048087152c002400380060012020d1a5000900fe80b8004807b151c002403b8a92001201cc727000900de39080048067064c00240318ae20012017c569000900ae23780048053140c014928d1c0100a60a9814d1d3d00766ad8004803715b40024017883e01b200ac4670009003e235800480170654002c00501f5001e7c1800921f50016014800f000a05f40038191001601242938139020616ec0d74005832e00a400b800f00ae00a40078005008a005200bc00f00d5002e0028669006e0b9c003801b0016065a007c00524e6026c002800f000e065c01c804300b60552007c00524e600a400e8139005605540028669006e00a400e8139032e11a40d782a70d86005c007836500f2033c092802f0eba05640ae810909b214c4544847d094a128c82e9184805f04943718005008a095c021837d016d00ae0d7815503060fda00bc029019e12b410f813f002e1b74117401d800a19a401b819100ea01245d2809b035e1d8c3cd81b9003a0622011c0d71e61006e01580be800b006c0028007032d006e0028029004600bc06282970526006c0aa80431bb2040a017c029000a02ca00dc01b03e100ae00381a48047021c002c00500e1006e024805d00e90016002821d073a0314014802300f2002c0c88165026a1cac01780cf035e0494019803b02f200ac08182971c3a052c07891550062006a015c02b00e500ee011802f0052033c0d78125006600a4067800b043a1cac1ce80c500f21994264803b007a37f4762866f0cda3b04761841b049100f6011819100fa3f6c69f403b843a0e74011807903224212019c21d073a0314021829301a249ea017c00500160874395839d018a01e43178643005e010c14980d10066183c0df82610f261d1407b403386ea0344062829302421fd2017c00b0c7e0872015c1650a62043403c81910d42117c071812d010637f2002c00b08f6049c06280290322023c002903300c20a640a540058052023c005847b024e08741ce8079032237f4002813e8047065407e400581fa0644011802f00560874002846d0112086c714402f85320a3c0628039008500ae011808f001600ac1ce9205011e0224891803b0fda438487380c308da3a2477e8323008607c412d870f1e4500ae011808f02da0e74017869300560142017c39d03d60fec54490e0805702142fc80430836034424890011d11008e0388005018a0a6402b8015807a14c40e6400b82da002c0ca821d000a0142005c6e702ca1c9c02a804d00de002c126837d01b61bec02c863100f6082c07180dd002a0bfc0cc82b704ce10c413e85d7225207aa00ac5370191002e03787270e4a031402a871d0322002c37d80a3052600540198155007a1b3408540158e4e1c9406281910e3a013402a806f00161bec93b806701460a4c373808f0296113422c818b0c8a02f4093802a801714dc38181910e4e015401f804d00fe0054017800b00ce18c439285f9082e04ba005c00b004500be37380e7012e0b02011d17b03d5005601f807f03221c9c02a8725011e0e74318804d067a005403785370dce0594642802302f6411417f823b00d21aa40f280bb008212fa011c015190a008c373816508ae1134229848d091200bc857809280ff)) (q (ReplayFast.packedGroup 4 0x4ec01b804d18062d5c6c280d106ea1d8c7c68af9006a040423d40018016001400780010276010402a800d0c12001c004801114de1b345174009800a00245f14011800a0104304800d0022006c08780191655004604a8004800f00145058ad3156a4b0c5464001800a00045058ad119920082000c005001e009400a80011992001c5f1801f00131b345a14007800a00940008cc9009a2d0c1ba80d1006e010c00b8079003a001c090817f00121dc461d83151fb9002600490e700ce37d2000c03b000a29540008a6f009a00dc80a80af145d0006002802b14aa1b34517837d04160a6c7c5909f0246209c7cb8a3d00220c4c00081e100261c2468d8daa804b29b400a800517c20a6400280a9004a3024026803707022d6c068809e804b001405486cd07762d6c066837d04160a6c80d909f0c861d4c3b1849d01f205146e5400f800a003c0138015009e332458f82970c2a0092013c00514da287414b8613002a009601580b9018e18f43df400f8072010400a80b9018e1fcc00780f31ce9008600a8ab4803f001452a8be1009e2f8c1328ab4800b0054019800b00421c1400f898b12e6003c0158021007200544ef89f1000a048491987070ee21d6461f89a1001a26ba011c6c3008a0012010c9f9007600ac02689af002a277c09d89f70a46) (q (ReplayFast.packedGroup 2 0x2b2c0058a69000e3014004800316ae31bc3b887590e5a00645c34003800a00ac000800b14d22b2c5ee80070012000c02085b100723014054837d001a00c4063863b0ec631f41098c371f1a3e2414280d5013208dc0118bec801300140158001180a2f74565800b14d2300c07a806304ca2c6a003c0050056) (ReplayFast.packedGroup 0 0x33002a0014015800117ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33298 : (runProg 6 (evenMask 217) (s33298,get4 s33298 0) p33298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h94 h96 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1010 20),Z5060,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u104 Z1850 104),Z5868,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2713 113),(R Z6778 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4170,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1198,Z5220,Z1198,Z1198⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6102,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u104 Z2872 104),Z7083,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4502 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5475,Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3208 u94 94),Z7571,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4774 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5644 u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5101,Z1111,Z1111⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2769,Z6820,Z2769,Z2769⟩⟩,⟨⟨Z250,Z4203,Z250,Z250⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u106 Z2183 106),(R Z6168 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2927 113),Z7215,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,(R (R Z4611 u60 60) u124 124),Z512,Z512⟩,⟨Z1409,(R (R Z5507 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2333 45),Z6428,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u96 Z3300 96),Z7638,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5695 u60 60) u124 124),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5126,Z1140,Z1140⟩,⟨(R u104 Z1963 104),Z6016,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2786,Z6850,Z2786,Z2786⟩⟩,⟨⟨(R Z294 u72 72),Z4316,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨Z2225,Z6238,Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z7347,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4700 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5554,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6460,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R Z7696 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z941 20),(R Z4840 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u106 Z1753 106),Z5782,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2577 49),Z6654,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4035 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z5182,Z1171,Z1171⟩,⟨(R u103 Z2022 103),Z6055,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6971,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z344 103),Z4374,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1356 u94 94),Z5434,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2269 106),(R Z6292 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3050 u124 124),Z7494,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4732,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5592,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6506,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3434,Z7761,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z994 20),(R Z4874 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1818,(R (R Z5814 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6700 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z5069,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R Z5872 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2734,Z6799,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4176,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1202 20),Z5230,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 Z2166 106),Z6126,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2877,Z7107,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R u109 Z2319 109),(R Z6400 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3233 u64 64),(R Z7577 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4780 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),Z5648,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5988,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,(R Z6828 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z262,Z4220,Z262,Z262⟩,⟨(R u29 Z1260 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2187 106),Z6186,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2939 113),(R Z7277 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4619,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1413,Z5516,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6436,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u96 Z3310 96),Z7643,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z883,(R Z4820 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5700,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6600 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u94 94),Z5136,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6024,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2805,Z6869,Z2805,Z2805⟩⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨Z1330,Z5306,Z1330,Z1330⟩,⟨Z2232,Z6250,Z2232,Z2232⟩,⟨(R Z3023 u60 60),(R Z7352 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4714,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),Z5573,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6472,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3372,Z7716,Z3372,Z3372⟩⟩,⟨⟨Z979,(R Z4847 u72 72),Z979,Z979⟩,⟨Z1765,(R (R Z5787 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6664,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1178,(R (R Z5187 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6062,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2840,Z6980,Z2840,Z2840⟩⟩,⟨⟨Z354,Z4408,Z354,Z354⟩,⟨Z1362,Z5441,Z1362,Z1362⟩,⟨(R (R Z2293 u76 76) u124 124),Z6356,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7501,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4755 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5612,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6514,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3455,Z7789,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z998 20),(R Z4894 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1826,Z5855,Z1826,Z1826⟩,⟨(R u20 Z2644 20),Z6720,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5960,Z1858,Z1858⟩,⟨Z2748,Z6806,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z4183,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1208 20),Z5234,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u106 Z2174 106),Z6144,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2882 104),Z7126,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z491,Z4584,Z491,Z491⟩,⟨Z1400,Z5498,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6408,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R Z7596 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z4799 u72 72),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5666,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2518 113),(R Z6566 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,Z5113,Z1122,Z1122⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨Z2778,Z6833,Z2778,Z2778⟩⟩,⟨⟨Z270,(R (R Z4242 u60 60) u124 124),Z270,Z270⟩,⟨(R u93 Z1287 93),Z5280,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R (R Z2970 u42 42) u60 60),Z7320,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z554,(R (R Z4682 u60 60) u124 124),Z554,Z554⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5527,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6448 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩,⟨⟨Z927,(R Z4824 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6636,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3996 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6031,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2818,Z6884,Z2818,Z2818⟩⟩,⟨⟨Z308,Z4356,Z308,Z308⟩,⟨Z1342,(R (R Z5310 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2238,Z6268,Z2238,Z2238⟩,⟨Z3042,Z7379,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z579 12),Z4720,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6484,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,(R Z7726 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z984 u84 84),(R Z4863 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),Z5805,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6674,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,Z5192,Z1184,Z1184⟩,⟨(R u104 Z2067 104),Z6076,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2853,(R Z7008 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R Z374 u16 16),Z4416,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R u45 Z2301 45),Z6364,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),Z7516,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4764 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6524,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3462,(R Z7826 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1833,Z5859,Z1833,Z1833⟩,⟨(R Z2675 u124 124),Z6737,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5096,Z1095,Z1095⟩,⟨(R u104 Z1862 104),Z5968,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2757,Z6813,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z4195,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1220 20),(R (R Z5244 u60 60) u124 124),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u106 Z2178 106),Z6154,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2888,Z7165,Z2888,Z2888⟩⟩,⟨⟨(R u106 Z503 106),Z4599,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,Z5502,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z6416,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7625,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5677 u60 60) u124 124),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z5122,Z1128,Z1128⟩,⟨(R u104 Z1951 104),Z6008,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2782,Z6842,Z2782,Z2782⟩⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨Z1304,Z5298,Z1304,Z1304⟩,⟨Z2211,Z6214,Z2211,Z2211⟩,⟨(R u106 Z2989 106),Z7341,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z558,Z4691,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5545,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6452,Z2382,Z2382⟩,⟨Z3325,(R Z7677 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),(R Z4834 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1736 u42 42),Z5775,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z6648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,Z5164,Z1164,Z1164⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6048,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2823 103),Z6925,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z340,Z4365,Z340,Z340⟩,⟨Z1349,Z5425,Z1349,Z1349⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z7394 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4726 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5583,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6492 u64 64),Z2435,Z2435⟩,⟨Z3397,(R Z7740 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u20 Z990 20),(R Z4867 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1808 103),Z5809,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),(R Z6686 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4136,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u45 Z2095 45),Z6084,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2867,(R Z7030 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4451,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1381,Z5464,Z1381,Z1381⟩,⟨(R u45 Z2306 45),Z6378,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7559,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z712 80),(R Z4769 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7844,Z3488,Z3488⟩⟩,⟨⟨(R u20 Z1006 20),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1844 u40 40),Z5864,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6763 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u20 Z1011 20),Z5064,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u104 Z1851 104),(R (R Z5869 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2714 113),Z6793,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4172,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z5221,Z1199,Z1199⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2873,Z7084,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4511,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5476,Z1389,Z1389⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3209 u94 94),Z7572,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4775 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,Z5103,Z1112,Z1112⟩,⟨(R Z1894 u39 39),Z5982,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2770,Z6822,Z2770,Z2770⟩⟩,⟨⟨Z258,Z4215,Z258,Z258⟩,⟨(R (R Z1250 u72 72) u84 84),Z5254,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u106 Z2184 106),Z6178,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2928 113),Z7227,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4612 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1410,Z5508,Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3304,Z7639,Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5697,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6592,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u94 94),Z5129,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1966 104),Z6018,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2787,(R Z6855 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u72 72),Z4320,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,Z5303,Z1327,Z1327⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨Z2999,Z7348,Z2999,Z2999⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4709 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6466,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,Z7698,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z942 20),(R Z4843 u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u106 Z1755 106),(R (R Z5783 u60 60) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4036 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,Z5183,Z1172,Z1172⟩,⟨(R u103 Z2029 103),Z6056,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),Z6975,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4384,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1358 u94 94),Z5438,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u106 Z2270 106),Z6350,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7495,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4751 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5593,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6508,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3451,(R Z7762 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z995 20),(R Z4890 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,(R (R Z5815 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6708 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1855 104),Z5954,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2736,Z6800,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4178 u60 60) u124 124),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1204,Z5231,Z1204,Z1204⟩,⟨(R u106 Z2170 106),Z6134,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u104 Z2878 104),Z7112,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u12 Z460 12),Z4567,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1394,Z5495,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6402,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z7582,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z5649,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,Z5110,Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5990,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z6829,Z2775,Z2775⟩⟩,⟨⟨Z263,Z4231,Z263,Z263⟩,⟨(R u29 Z1261 29),Z5275,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2188 106),Z6188,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2942,Z7285,Z2942,Z2942⟩⟩,⟨⟨Z531,Z4620,Z531,Z531⟩,⟨(R u20 Z1415 20),(R (R Z5518 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3311 u124 124),Z7646,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4821 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6630,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩⟩,⟨⟨⟨Z87,(R Z3991 u72 72),Z87,Z87⟩,⟨(R Z1147 u94 94),(R (R Z5154 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6026 u64 64),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2809,(R Z6873 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R Z299 u72 72),Z4336,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,(R (R Z5307 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2235,Z6252,Z2235,Z2235⟩,⟨Z3037,(R Z7361 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z573 12),Z4715,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6474,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R Z7717 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z980,(R Z4848 u72 72),Z980,Z980⟩,⟨(R Z1787 u39 39),Z5802,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z6666,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4043 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1179,Z5188,Z1179,Z1179⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6066,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2841,(R Z6981 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z356,(R (R Z4410 u60 60) u124 124),Z356,Z356⟩,⟨Z1368,Z5442,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z6358,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7505,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4756 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2478 104),Z6516,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3456,(R Z7790 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1827,Z5856,Z1827,Z1827⟩,⟨(R u20 Z2647 20),Z6725,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5089,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨Z2749,Z6807,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4184,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1211,Z5238,Z1211,Z1211⟩,⟨(R u106 Z2175 106),Z6146,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2883 104),(R Z7127 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u106 Z492 106),Z4585,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1401,Z5499,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,(R Z7617 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4800 u72 72),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 Z1639 96),Z5667,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2519 113),(R Z6567 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z5114,Z1124,Z1124⟩,⟨(R Z1945 u40 40),Z6002,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2779,(R Z6838 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z281,(R (R Z4243 u60 60) u124 124),Z281,Z281⟩,⟨(R u93 Z1292 93),Z5281,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6208,Z2199,Z2199⟩,⟨(R u106 Z2978 106),Z7321,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z555,(R (R Z4683 u60 60) u124 124),Z555,Z555⟩,⟨(R u96 Z1440 96),Z5528,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2363 109),Z6449,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7667,Z3320,Z3320⟩⟩,⟨⟨Z929,(R Z4825 u72 72),Z929,Z929⟩,⟨Z1712,(R (R Z5705 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4000 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,Z5161,Z1155,Z1155⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6034,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2820,Z6890,Z2820,Z2820⟩⟩,⟨⟨Z321,(R (R Z4358 u60 60) u124 124),Z321,Z321⟩,⟨Z1343,(R (R Z5311 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨Z3043,(R Z7382 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4722 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1493 93),Z5579,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6488,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3392,(R Z7729 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z985 u84 84),(R Z4864 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),Z5806,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨(R u104 Z2068 104),Z6078,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2863 u40 40),(R Z7021 u64 64),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4418,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1375,(R (R Z5451 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u45 Z2303 45),Z6366,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),(R Z7521 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),Z5623,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,(R Z7829 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4899 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1834,(R (R Z5860 u60 60) u124 124),Z1834,Z1834⟩,⟨(R (R Z2676 u84 84) u124 124),Z6742,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨(R u104 Z1863 104),Z5974,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2762,(R Z6817 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z244,Z4196,Z244,Z244⟩,⟨(R u96 Z1229 96),Z5245,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u106 Z2180 106),Z6156,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2893,(R Z7169 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z504 106),Z4601,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1406,(R (R Z5503 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3292,(R Z7629 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),Z5678,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5123,Z1131,Z1131⟩,⟨(R u104 Z1953 104),Z6010,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2783,Z6843,Z2783,Z2783⟩⟩,⟨⟨Z291,Z4251,Z291,Z291⟩,⟨Z1307,Z5299,Z1307,Z1307⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨Z2990,(R Z7342 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z559 u76 76),Z4692,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),Z5546,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z6454,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,Z7680,Z3326,Z3326⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1737 u42 42),(R (R Z5776 u60 60) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),(R Z6650 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4015 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z6947,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4367,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z6278,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3047 u124 124),(R Z7397 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4727 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6494,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3399,Z7748,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z991 20),(R Z4871 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),Z5810,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),(R Z6688 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4152,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1195,Z5217,Z1195,Z1195⟩,⟨(R Z2107 u42 42),Z6086,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2868,Z7056,Z2868,Z2868⟩⟩,⟨⟨Z406,Z4467,Z406,Z406⟩,⟨Z1383,Z5468,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6380,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R Z7560 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z722 u94 94),(R Z4770 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5641,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7851 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4903 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u104 Z1845 104),Z5865,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6767,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1015 20),Z5067,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1852,(R (R Z5870 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z6794,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4174,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,Z5226,Z1200,Z1200⟩,⟨(R u106 Z2164 106),Z6118,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2874 104),Z7095,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4555,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5478 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z6396,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7573,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),(R Z4778 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5984,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2771,Z6823,Z2771,Z2771⟩⟩,⟨⟨Z259,Z4216,Z259,Z259⟩,⟨Z1254,(R (R Z5255 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u106 Z2185 106),Z6182,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2933 113),(R Z7237 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4615,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u96 Z3305 96),Z7641,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5698,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6596,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3983 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u94 94),Z5133,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1969,Z6020,Z1969,Z1969⟩,⟨Z2796,Z6863,Z2796,Z2796⟩⟩,⟨⟨(R Z296 u72 72),Z4332,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1328,(R (R Z5304 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3011,Z7349,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4711 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),Z5557,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2398 45),Z6468,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,Z7703,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z943 20),(R Z4845 u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u106 Z1756 106),Z5785,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2579 49),Z6658,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1173,(R (R Z5184 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6058,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2833 103),Z6976,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4386,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1359 u94 94),Z5439,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2273,Z6352,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4753 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6510,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3452,Z7776,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z5853,Z1821,Z1821⟩,⟨Z2628,(R Z6712 u64 64),Z2628,Z2628⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5071,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1856 104),Z5956,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2742,Z6801,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4179 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1205,(R (R Z5232 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u106 Z2171 106),Z6136,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2879,(R Z7117 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z465,Z4576,Z465,Z465⟩,⟨Z1395,(R (R Z5496 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6404,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z7583,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4782 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6562,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5992,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z6830,Z2776,Z2776⟩⟩,⟨⟨Z267,Z4239,Z267,Z267⟩,⟨(R u93 Z1281 93),Z5276,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨Z2946,(R Z7289 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z550,Z4680,Z550,Z550⟩,⟨(R u12 Z1416 12),Z5523,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6444,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3317,(R Z7651 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z908,(R Z4822 u72 72),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5702 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R Z3992 u72 72),Z88,Z88⟩,⟨Z1148,Z5156,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6028 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2810 u39 39),Z6876,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨Z1337,Z5308,Z1337,Z1337⟩,⟨Z2236,Z6254,Z2236,Z2236⟩,⟨Z3038,Z7363,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z574 12),Z4716,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),Z5575,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6476,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3375,(R Z7722 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z981,(R Z4859 u72 72),Z981,Z981⟩,⟨(R Z1788 u39 39),Z5803,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6668,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,(R (R Z5190 u60 60) u124 124),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6068,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2844,(R Z6991 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z359,(R (R Z4412 u60 60) u124 124),Z359,Z359⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6360,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7506,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,(R Z4758 u72 72),Z671,Z671⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6518,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3458,(R Z7822 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4896 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1828,(R (R Z5857 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2649 u60 60),(R Z6730 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z5090,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z5964,Z1860,Z1860⟩,⟨Z2750,Z6811,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4187,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1213 20),Z5241,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u106 Z2176 106),Z6150,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u104 Z2885 104),(R Z7157 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u106 Z495 106),Z4587,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1402,(R (R Z5500 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7618,Z3260,Z3260⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4801 u72 72),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5675,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z5115,Z1125,Z1125⟩,⟨(R Z1946 u40 40),Z6004,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2780,Z6839,Z2780,Z2780⟩⟩,⟨⟨Z282,(R (R Z4244 u60 60) u124 124),Z282,Z282⟩,⟨(R u93 Z1293 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨Z2979,Z7332,Z2979,Z2979⟩⟩,⟨⟨Z556,(R (R Z4684 u60 60) u124 124),Z556,Z556⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5529 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z6450,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3321,Z7670,Z3321,Z3321⟩⟩,⟨⟨(R Z930 u84 84),(R Z4828 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1733 u42 42),(R (R Z5706 u60 60) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),Z6640,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4009 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R (R Z5162 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6038,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2821 103),(R Z6900 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4360 u60 60) u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨Z3044,(R Z7387 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4723 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1494 93),Z5580,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6489 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3393,Z7734,Z3393,Z3393⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4865 u60 60) u72 72) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),Z5807,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z6682,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6080,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7026 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4436,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u45 Z2304 45),Z6368,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3181 u64 64),Z7552,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4766 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5638,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R Z6530 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,(R Z7832 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4900 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1838,(R (R Z5861 u60 60) u124 124),Z1838,Z1838⟩,⟨(R Z2677 u84 84),(R Z6747 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3853,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R (R Z5099 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨Z2764,Z6818,Z2764,Z2764⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1231,Z5249,Z1231,Z1231⟩,⟨(R u106 Z2181 106),Z6160,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2895 49),Z7176,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4605,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,Z5505,Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z6424,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u96 Z3294 96),Z7636,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5693,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1133,(R (R Z5124 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u104 Z1961 104),Z6012,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2784,(R Z6847 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z292,Z4252,Z292,Z292⟩,⟨Z1311,(R (R Z5300 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2223,Z6218,Z2223,Z2223⟩,⟨(R u106 Z2991 106),Z7344,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4698 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z6456,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R Z7684 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z934,(R Z4836 u72 72),Z934,Z934⟩,⟨(R u106 Z1749 106),Z5777,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,(R Z6651 u64 64),Z2575,Z2575⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1169,Z5179,Z1169,Z1169⟩,⟨(R u103 Z2019 103),Z6052,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z6948,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4368,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u94 94),(R (R Z5428 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u12 Z2251 12),Z6284,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3048 u124 124),Z7489,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4728 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6496,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3432,(R Z7753 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u20 Z992 20),(R Z4872 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1810 103),(R (R Z5811 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4155,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1196,Z5218,Z1196,Z1196⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6098 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u104 Z2869 104),Z7057,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5470 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3206 u94 94),Z7567,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z724,(R Z4771 u72 72),Z724,Z724⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5642,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2508 113),Z6542,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R u20 Z1008 20),Z5058,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1847,(R (R Z5866 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6768,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4175,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,Z5229,Z1201,Z1201⟩,⟨(R u106 Z2165 106),Z6122,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u104 Z2876 104),(R Z7106 u64 64),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1391,Z5479,Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R Z6398 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),Z7576,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4779 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1116,Z5106,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5986,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6825,Z2773,Z2773⟩⟩,⟨⟨Z261,Z4219,Z261,Z261⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2186 106),Z6184,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2934 113),(R Z7247 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4616,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1412,Z5515,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u96 Z3306 96),(R Z7642 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5699 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6598 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u94 94),(R (R Z5135 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨Z2802,(R Z6868 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z297 u72 72),Z4333,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1329,Z5305,Z1329,Z1329⟩,⟨Z2231,Z6246,Z2231,Z2231⟩,⟨Z3018,Z7351,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4712 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z5572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6470,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,Z7712,Z3341,Z3341⟩⟩,⟨⟨Z962,(R (R (R Z4846 u60 60) u72 72) u124 124),Z962,Z962⟩,⟨Z1761,(R (R Z5786 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1175,Z5185,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6060,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2835,Z6977,Z2835,Z2835⟩⟩,⟨⟨(R Z347 u72 72),Z4402,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1360,(R (R Z5440 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u106 Z2279 106),Z6354,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4754 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5596,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6512,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3454,(R Z7781 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z997 20),(R Z4892 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,(R (R Z5854 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u20 Z2638 20),Z6713,(R u20 Z2638 20),(R u20 Z2638 20)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z5072,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1857 104),Z5958,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2743,(R Z6805 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4180 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1207 20),Z5233,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u106 Z2172 106),Z6142,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u104 Z2880 104),Z7123,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4580 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1396,Z5497,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7587 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z776,(R Z4783 u72 72),Z776,Z776⟩,⟨(R u96 Z1637 96),(R (R Z5651 u60 60) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5112 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z2777,Z6832,Z2777,Z2777⟩⟩,⟨⟨Z268,Z4240,Z268,Z268⟩,⟨(R u93 Z1286 93),Z5279,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z7319 u64 64),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z551,(R (R Z4681 u60 60) u124 124),Z551,Z551⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5526,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6446 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩,⟨⟨Z926,(R (R (R Z4823 u60 60) u72 72) u124 124),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5703,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3994 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1152,Z5159,Z1152,Z1152⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6030,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2817,(R Z6877 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z306,Z4354,Z306,Z306⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨Z3041,(R Z7369 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z575 12),Z4719,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1491 93),Z5577,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6478,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩,⟨⟨(R Z983 u84 84),(R Z4862 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R (R Z5804 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6672 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5191 u60 60) u124 124),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6074,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2847,Z7003,Z2847,Z2847⟩⟩,⟨⟨Z365,Z4414,Z365,Z365⟩,⟨Z1370,Z5448,Z1370,Z1370⟩,⟨(R u45 Z2300 45),Z6362,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R Z7511 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z692 u16 16),(R Z4763 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5621,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2480 80),Z6520,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3460,Z7825,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4897 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1832,Z5858,Z1832,Z1832⟩,⟨Z2660,Z6736,Z2660,Z2660⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5093,Z1091,Z1091⟩,⟨(R u104 Z1861 104),Z5966,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z4188,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,Z5242,Z1217,Z1217⟩,⟨(R u106 Z2177 106),Z6152,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u104 Z2886 104),(R Z7162 u64 64),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z502,Z4588,Z502,Z502⟩,⟨Z1403,Z5501,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R Z7622 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4803 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5676,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2522,Z6576,Z2522,Z2522⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z5118,Z1127,Z1127⟩,⟨(R Z1948 u40 40),Z6006,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,Z6841,Z2781,Z2781⟩⟩,⟨⟨Z283,Z4247,Z283,Z283⟩,⟨(R u93 Z1299 93),Z5283,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R u106 Z2982 106),Z7336,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨(R u29 Z1468 29),Z5530,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),Z6451,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3323,(R Z7672 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z931 u84 84),(R Z4833 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R (R Z5758 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4010 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5163,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6046,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2822,Z6905,Z2822,Z2822⟩⟩,⟨⟨(R Z323 u39 39),Z4364,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1348,Z5422,Z1348,Z1348⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨Z3045,Z7390,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4724 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1495 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z6490 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3395,Z7735,Z3395,Z3395⟩⟩,⟨⟨Z988,(R Z4866 u72 72),Z988,Z988⟩,⟨Z1799,(R (R Z5808 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6684,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4134,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1190,Z5213,Z1190,Z1190⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R (R Z2866 u40 40) u64 64),Z7029,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4449,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1380,Z5453,Z1380,Z1380⟩,⟨(R u45 Z2305 45),Z6374,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),(R Z7556 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4767 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),Z5639,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7835,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1840 u40 40),(R (R Z5863 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6753,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5100,Z1108,Z1108⟩,⟨Z1868,Z5978,Z1868,Z1868⟩,⟨Z2768,Z6819,Z2768,Z2768⟩⟩,⟨⟨Z249,Z4200,Z249,Z249⟩,⟨(R u96 Z1236 96),Z5252,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u106 Z2182 106),(R Z6166 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2921 113),(R Z7187 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4608,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R Z5506 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z6426,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u96 Z3299 96),Z7637,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5694,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1134,Z5125,Z1134,Z1134⟩,⟨(R u104 Z1962 104),Z6014,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2785,Z6849,Z2785,Z2785⟩⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2224,(R Z6232 u64 64),Z2224,Z2224⟩,⟨(R u106 Z2992 106),Z7346,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4699 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5553,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6458,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R Z7686 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z936,(R Z4837 u72 72),Z936,Z936⟩,⟨(R u106 Z1752 106),(R (R Z5780 u60 60) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),(R Z6652 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4027 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1170,(R (R Z5180 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u103 Z2021 103),Z6054,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6959,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z343,Z4370,Z343,Z343⟩,⟨(R Z1355 u94 94),Z5430,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u12 Z2260 12),(R Z6290 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3049 u124 124),Z7490,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4731,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5589,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6500,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3433,(R Z7758 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6694,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4156,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1197,(R (R Z5219 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6100 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2871,Z7061,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z4477,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,Z5472,Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3207 u94 94),Z7568,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4772 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5643,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2509 113),Z6544,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨(R u20 Z1009 20),Z5059,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u104 Z1849 104),(R (R Z5867 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2708 113),Z6777,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33298 ok33298)
