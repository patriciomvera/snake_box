import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1153055660595642472) (lf 57349)) (node (lf 10551816850382935736334) (lf 7379472327789397770256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825541145) (lf 8265105209906579554348) (lf 3825541145) (lf 3825541145)) (node (lf 16980353181) (lf 1130538757407031332) (lf 16980353181) (lf 16980353181))) (node (node (lf 40133315338247) (lf 3391821) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920940896786378440712) (lf 9298167903037351002136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 774708756574732316) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452263) (lf 8855193846986918133790) (lf 16040452263) (lf 16040452263)) (node (lf 110514274869385) (lf 13690896460) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 127552879132686) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859493557) (lf 7527082322370501181480) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 738675560569667598) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 127556637229126) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 864770298930003984) (lf 1351717) (lf 1351717)) (node (lf 864792845495894168) (lf 7379562416274619760686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 843877) (lf 1130511270958104632) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 774704903452196892) (lf 12416524425) (lf 12416524425)) (node (lf 175926223011896) (lf 12214501430) (lf 175926223011896) (lf 175926223011896)) (node (lf 132506789388457) (lf 8707610875103090622472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6420178585566483398790) (lf 774708756708950046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174669969) (lf 8264952079822667284510) (lf 16174669969) (lf 16174669969)) (node (lf 12249124504285601153036) (lf 16107044948) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952557) (lf 134150351650836) (lf 17248952557) (lf 17248952557))) (node (node (lf 118209782145171) (lf 105564055699520) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 8855337967672552390696) (lf 31339772698647) (lf 31339772698647)) (node (lf 712777) (lf 1130531059751780372) (lf 712777) (lf 712777)) (node (lf 141304224719085) (lf 17181818990) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 8855446040869469945872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056383) (lf 11677630510) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 8264961085922410414108) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930637) (lf 78074720927756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 918841537642201128) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475229286544) (lf 9298077834343338311710) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1071978770662473870) (lf 1130484879457419272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566579) (lf 1153051257046138902) (lf 8389566579) (lf 8389566579))) (node (node (lf 3825410069) (lf 13691543628) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 9298239969427482083368) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 16845930564) (lf 778267) (lf 778267)) (node (lf 1157563658807279808) (lf 1153022670817132582) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 783709903683698712) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107757) (lf 105565196386356) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 89619862028304) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218125) (lf 1134992876326518812) (lf 15906218125) (lf 15906218125)) (node (lf 15503909063) (lf 9298077857433082495048) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590605) (lf 135249326424076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657363) (lf 1008900885470511148) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174882961) (lf 1107970729612066824) (lf 16174882961) (lf 16174882961)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 2097179) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1153055657374416952) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 9297933711458680799248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974297) (lf 8855446056262632734764) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 7895918118056491204636) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575599) (lf 9298239976024551850036) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 127552476479496) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 864780749122306076) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 774706002963824670) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 135249460641806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84023517546404981246148614) (lf 1008905283517022260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 17181491270) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 900799095949033488) (lf 55528894341157) (lf 55528894341157)) (node (lf 499755) (lf 7527172397661583638574) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 1130533261190987832) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 9297933718055750565916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17248559293) (lf 9298167919530025418806) (lf 17248559293) (lf 17248559293)) (node (lf 1080992019110461608) (lf 1153022668803866632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 149534722342924) (lf 864780749256523806) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953428113) (lf 8264961087021922041886) (lf 12953428113) (lf 12953428113)) (node (lf 15906480325) (lf 123159664394326) (lf 15906480325) (lf 15906480325)) (node (lf 1974505) (lf 9003056024455457079316) (lf 1974505) (lf 1974505))) (node (node (lf 118209782145159) (lf 1135012670153392192) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633258023) (lf 8265060171711282511912) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256153) (lf 738675561106538518) (lf 6510256153) (lf 6510256153)) (node (lf 9445872513900345131228) (lf 6789149506826970382372) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 131951059927056) (lf 30239724199943) (lf 30239724199943)) (node (lf 1400987) (lf 8855446057362144362542) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532865973856059428) (lf 8265006121918684200988) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1026930679425286276) (lf 1135012667535818816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792233005) (lf 7231790286609372577804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 1080971124227833896) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 1080950779504394270) (lf 3691405331) (lf 3691405331)) (node (lf 1679505) (lf 738675560167014408) (lf 1679505) (lf 1679505)) (node (lf 7852433461) (lf 108862657576996) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 138549404860500) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 8264925065921484406828) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 15838961772) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1153051258119880742) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 8264952076524132401176) (lf 1384489) (lf 1384489)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 140754334679156) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899528773) (lf 13422461000) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167084) (lf 7305658327697637818380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339658901) (lf 11544059948) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 9297933724652820332584) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 108863999754296) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478020865789331144716) (lf 7379400270195359711248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339772715033) (lf 9298059827641410191404) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 747687708499165220) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1153030369411907652) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 7527082309176361648144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288703145) (lf 138550008840236) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 1044926383417786406) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 6346436651858344083484) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819226783) (lf 864791189650931766) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 963859940924637212) (lf 10671497359) (lf 10671497359)) (node (lf 12953444525) (lf 94568603549726) (lf 12953444525) (lf 12953444525)) (node (lf 1044945627757707400) (lf 131955086458956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192107241) (lf 1153051256509267982) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 900819991971561526) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 7379562412976084877352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 1130537656418992142) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 135255500439656) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 8265060158517142978576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94905178124558540946620442) (lf 918829987132964910) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876131) (lf 140754334187576) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3342703) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 7895990175650529263644) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 1080992018976014504) (lf 8707754990291166740488) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956877) (lf 10940039198) (lf 9731956877) (lf 9731956877)) (node (lf 16174817449) (lf 105563719991326) (lf 16174817449) (lf 16174817449)) (node (lf 130305886822541) (lf 9298240000213807661152) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395719213236274) (lf 108861718052886) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026205551422750854) (lf 1135017068199903304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 1080956277062533160) (lf 101717107957927) (lf 101717107957927)) (node (lf 794649) (lf 11007123492) (lf 794649) (lf 794649)) (node (lf 9335178535360133824700) (lf 9002839860469435924516) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 7895918115857467949080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 138550143057966) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 140754334302278) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234469) (lf 918820091528314908) (lf 11611234469) (lf 11611234469)) (node (lf 12027664485213765386246) (lf 8855446067257749012544) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 110016824881924623630434348) (lf 91268860657676) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 8855401012569777553438) (lf 12148170899) (lf 12148170899)) (node (lf 1974497) (lf 1130504670667014152) (lf 1974497) (lf 1974497)) (node (lf 139104664576181) (lf 134151425392676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122707067016) (lf 14362001443) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651925142) (lf 8264952087519248678956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 15972917358) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1153030368606601272) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 8265042148516679974936) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 78074452492296) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 918823944382414872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 9298239962830412316700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 4899528713) (lf 123158724870216) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999))) (node (node (lf 702645114753925252) (lf 900815593925050414) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593222676) (lf 783718699776720936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852433429) (lf 1130512367516958732) (lf 7852433429) (lf 7852433429)) (node (lf 135805122822326) (lf 134152767569976) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 103914386137229) (lf 6346391609265000529936) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 8265060173910305767468) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 882795697320525860) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 1153055658179723332) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 98965710602256) (lf 1351843) (lf 1351843)) (node (lf 7084382990303170461848) (lf 819750795330633774) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 193520556818524) (lf 1130538757541249062) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342749833) (lf 8855193845887406506012) (lf 11342749833) (lf 11342749833)) (node (lf 1441187619047702584) (lf 109963377180726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7584161833) (lf 8560027915313891016712) (lf 7584161833) (lf 7584161833))) (node (node (lf 96217938911367) (lf 1080953531236483100) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745435793) (lf 8264925058224903012382) (lf 11745435793) (lf 11745435793)) (node (lf 1663115) (lf 1080987063388209236) (lf 1663115) (lf 1663115)) (node (lf 1974511) (lf 101165002326036) (lf 1974511) (lf 1974511))) (node (node (lf 118207768879239) (lf 1135007172595253302) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 105564391079976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 828747553519894548) (lf 5839167561) (lf 5839167561)) (node (lf 14020088513050675347516) (lf 135255768875116) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1008885487811330064) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056381) (lf 963865983540953134) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 810733700471226396) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 9298059838636526469184) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 1153049057083326472) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940489) (lf 819747502097350696) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475363537064) (lf 109961766567966) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1958087) (lf 698134917183275016) (lf 1958087) (lf 1958087)) (node (lf 16577880275) (lf 135249997512726) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 112161125466188) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 117659019165736) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007709) (lf 12349300792) (lf 1007709) (lf 1007709)) (node (lf 141303419248833) (lf 9003074047650059616292) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 92369177608216) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074925) (lf 7527136372163099492404) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 1108013062084804712) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684992677) (lf 112160655638556) (lf 12684992677) (lf 12684992677)) (node (lf 14430052551) (lf 131954281152576) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091621) (lf 127552744914956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83417800140907063963435012) (lf 918828892922937388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 9298167906335885885470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758963857) (lf 1044920334828765192) (lf 13758963857) (lf 13758963857)) (node (lf 138554908754100) (lf 108862791794726) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 101165338624136) (lf 15033172035) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515577) (lf 8855256905078282829868) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 16509747227) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 1153049060304551992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 1008889885857841176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564735) (lf 1135006070466052148) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1153002877594271752) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 1134996726496591896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452175) (lf 7379454321087469649950) (lf 11745452175) (lf 11745452175)) (node (lf 57729259970569) (lf 963882476215369804) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 90169483231246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733705035423876) (lf 963865988708352046) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573477) (lf 9297942731852075089960) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839052823) (lf 1107970729880502284) (lf 5839052823) (lf 5839052823)) (node (lf 974953) (lf 127556503011396) (lf 974953) (lf 974953))) (node (node (lf 990895282651873428) (lf 86871082516496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825639449) (lf 1008900880974118956) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 1044925283906158628) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 1153055658313941062) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 1153056760107286632) (lf 155653)) (node (lf 10551960982613777399830) (lf 7527046280379342618640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94298575369917379513745432) (lf 8855401020266358947884) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826911) (lf 140748495478820) (lf 1826911) (lf 1826911))) (node (node (lf 13745036271621) (lf 3539277) (lf 13745036271621) (lf 13745036271621)) (node (lf 10920940896786378424328) (lf 123155503644696) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4228309023) (lf 8855446060660679245876) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 783715955829489692) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819226767) (lf 9297915704756752678942) (lf 12819226767) (lf 12819226767)) (node (lf 15638012103) (lf 8265105227498765598796) (lf 15638012103) (lf 15638012103)) (node (lf 1080995317913796782) (lf 129751902421006) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650327059) (lf 864790095440904244) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 810740297540993064) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130493675953225742) (lf 135804116164759) (lf 135804116164759)) (node (lf 958521) (lf 129755660517446) (lf 958521) (lf 958521)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8265006115321614434320) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845361676440) (lf 864786791604420654) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 876645) (lf 1130512370469748792) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3359083) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637881001) (lf 7895981168451274506268) (lf 15637881001) (lf 15637881001)) (node (lf 12953575609) (lf 8265105215404137693238) (lf 12953575609) (lf 12953575609)) (node (lf 128108474212521) (lf 1153012773199069192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 783715955963707422) (lf 1187857) (lf 1187857)) (node (lf 12953428137) (lf 8855247890182446678046) (lf 12953428137) (lf 12953428137)) (node (lf 13758980237) (lf 16912449620) (lf 13758980237) (lf 13758980237)) (node (lf 1974509) (lf 135249863294996) (lf 1974509) (lf 1974509))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 9298059825442386935848) (lf 65424767508519) (lf 65424767508519)) (node (lf 712729) (lf 1130534358286712852) (lf 712729) (lf 712729)) (node (lf 141304224719069) (lf 135256305746036) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 9298167898639304491024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 100066027552796) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026932878649893058) (lf 963875879145603136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930605) (lf 81373255860236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 1008898686447255592) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 112160789856286) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 698140414741495816) (lf 1679561) (lf 1679561)) (node (lf 7852679253) (lf 91270471270436) (lf 7852679253) (lf 7852679253))) (node (node (lf 3825410057) (lf 117653516222499) (lf 3825410057) (lf 3825410057)) (node (lf 100617327796375) (lf 131952670539816) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 16845946950) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 1153029267886997542) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 7895990173451506008088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389107741) (lf 900818887158333492) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 1130537662861443182) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 1134996725959720976) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 10469670940) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036103) (lf 112163608428616) (lf 14430036103) (lf 14430036103)) (node (lf 139104127590573) (lf 17181016076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 1008913530458210348) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 6641602578033813061672) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080987069563076752) (lf 1130538755527983112) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7986667575) (lf 135251071254566) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 8264825971336519286800) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 105564659515436) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 2097307) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1153056756886061112) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 1138821) (lf 1138821)) (node (lf 999886538786652302) (lf 94567664025616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719529) (lf 9298167914032467279916) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431))) (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524455) (lf 8264852999531353325596) (lf 12416524455) (lf 12416524455)) (node (lf 12953575583) (lf 131953475846196) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 900809546141335580) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 8855446073854818779212) (lf 13490495625) (lf 13490495625)) (node (lf 202317723713644) (lf 17181032462) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 87421443301523) (lf 1135006073083625524) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 7379517376979811090472) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 1130512367651176462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007731) (lf 129757942218856) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 8265042144118633463824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516147) (lf 8265042160611307880494) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 1071957876786708536) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3162479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 17248559289) (lf 123157516910646) (lf 17248559289) (lf 17248559289)) (node (lf 8855486620552901755048) (lf 8707745983091911983112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 149534722342920) (lf 900809546275553310) (lf 149534722342920) (lf 149534722342920)) (node (lf 16174817453) (lf 100066161770526) (lf 16174817453) (lf 16174817453)) (node (lf 13758931085) (lf 9298239994716249522262) (lf 13758931085) (lf 13758931085)) (node (lf 2105585) (lf 1153051256911921172) (lf 2105585) (lf 2105585))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 112161460944936) (lf 65424633159703) (lf 65424633159703)) (node (lf 696393) (lf 1044920335768289302) (lf 696393) (lf 696393)) (node (lf 9445872513900345131196) (lf 8560036937906308562980) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 1130534361642156102) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532857727317475340) (lf 105563585773596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1026932878448541828) (lf 12885590080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110016824881924623630630988) (lf 7305577262904345001996) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 1134999476013858856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717969971) (lf 1134993975838146590) (lf 7717969971) (lf 7717969971)) (node (lf 1843401) (lf 747682759421771784) (lf 1843401) (lf 1843401)) (node (lf 68727329300565) (lf 127554355527716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 101715094462601) (lf 1335380) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 95669054717996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 16846258284) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8560172056890246201400) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980123837) (lf 918833285667848244) (lf 16980123837) (lf 16980123837)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 810737553325326360) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637770711055) (lf 8855446047466539712540) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 8560117989505461846028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 94569274638376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771729391762) (lf 16845471756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805928259766) (lf 127555697705016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10478164998020038606868) (lf 7526974222785304559632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655849) (lf 109962706092076) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 9003056050843736145988) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 810727103401459728) (lf 1335331) (lf 1335331)) (node (lf 106115288703129) (lf 7896017207143898185774) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869320014209030) (lf 3514795) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 128105521160359) (lf 128105521160359)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 1008892084880695324) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745468561) (lf 7527055295275178770462) (lf 11745468561) (lf 11745468561)) (node (lf 7181279307) (lf 138552156323916) (lf 7181279307) (lf 7181279307)) (node (lf 16175194349) (lf 82473304375316) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985504407) (lf 100066497560630) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 864783493069537320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 10403086356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 17181769832) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 8855355968876922372112) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 7896125293534955274286) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 891820488761327684) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 9002902895471056437256) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 774711505823563816) (lf 9731956873) (lf 9731956873)) (node (lf 16174620817) (lf 900806792530427934) (lf 16174620817) (lf 16174620817)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 127553416003606) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 13423108168) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1134999473396285480) (lf 101717107957911) (lf 101717107957911)) (node (lf 598041) (lf 16845668388) (lf 598041) (lf 598041)) (node (lf 141304224686305) (lf 1153022670682914852) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 8264852997332330070040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234445) (lf 7896125283639350624284) (lf 11611234445) (lf 11611234445)) (node (lf 12027736542807803314182) (lf 9298167925027583557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016824868412175078228012) (lf 101164465455116) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190542357) (lf 810742501865848876) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 9298122870339612098590) (lf 16308936883) (lf 16308936883)) (node (lf 1843345) (lf 882790748243132424) (lf 1843345) (lf 1843345)) (node (lf 139104664461493) (lf 135250937036836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165338640532) (lf 14362632278) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 98967589650476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 16846274670) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 8707908139066776682552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 109961363914776) (lf 57728185999399) (lf 57728185999399)) (node (lf 12684992669) (lf 112162266251316) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 1152999579059339272) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 89620398899224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852390) (lf 131951865233436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259986953) (lf 9298239987019668127816) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929839) (lf 6789077437138304417806) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 810733705035423890) (lf 918829992434565166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740197) (lf 7895990182247599030312) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 135252279214136) (lf 7986913385) (lf 7986913385))) (node (node (lf 121506572181645) (lf 7526983229984559317008) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543157) (lf 9298077842039919706156) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 1130511269615927332) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 1153056757691367492) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8264961079325340647440) (lf 1368227) (lf 1368227)) (node (lf 864792845495992488) (lf 7896026214343152943150) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821471) (lf 140748629696550) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749925) (lf 92369446043676) (lf 15637749925) (lf 15637749925)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129453998121) (lf 1153011673687425032) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480967) (lf 1134996726765027356) (lf 10671480967) (lf 10671480967)) (node (lf 16174669993) (lf 95668115193886) (lf 16174669993) (lf 16174669993)) (node (lf 1679437) (lf 1135030259721961556) (lf 1679437) (lf 1679437)) (node (lf 141303419347177) (lf 107762072190996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782161559) (lf 12215148598) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 900812290088566824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 712789) (lf 1130504671472320532) (lf 712789) (lf 712789)) (node (lf 14020088513050675216444) (lf 17181802604) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 1134986279256752144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564851) (lf 1008901980485746734) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 109964048269376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613))) (node (node (lf 1187981) (lf 864783498371137576) (lf 1187981) (lf 1187981)) (node (lf 1080959579624636560) (lf 918821191039942686) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1630351) (lf 1130480481410842632) (lf 1630351) (lf 1630351)) (node (lf 16577880243) (lf 17181098006) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 1008918477656555596) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 8855446054063609479208) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 12349038648) (lf 761883) (lf 761883)) (node (lf 141304157569248) (lf 1153051257985663012) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 774702704428941336) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074909) (lf 864790090139303988) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 1130538761970434152) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 963856087936303132) (lf 11611185293) (lf 11611185293)) (node (lf 13490512007) (lf 138551351017536) (lf 13490512007) (lf 13490512007)) (node (lf 139104396091597) (lf 129751768203276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840616371656237074) (lf 94568939421740) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 15101173905) (lf 1130531058946473992) (lf 15101173905) (lf 15101173905)) (node (lf 134706416615604) (lf 127554489745446) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 16510050422) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 9003074058645175894072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 10201235480) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592311) (lf 12080283700) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 82472499068936) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 10939990040) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040452267) (lf 756691604454309918) (lf 16040452267) (lf 16040452267)) (node (lf 7047028745) (lf 1008918473160163404) (lf 7047028745) (lf 7047028745)) (node (lf 16175194347) (lf 91268994875406) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 95668786282536) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 698139315632504846) (lf 7986667543) (lf 7986667543)) (node (lf 7986815033) (lf 134153572876356) (lf 7986815033) (lf 7986815033))) (node (node (lf 990895282651873420) (lf 8264898028930557345808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953443865) (lf 1080958476085788716) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1130533259848810532) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 1153056757825585222) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 1153055660864077932) (lf 155659)) (node (lf 10551960982613777399822) (lf 8264916043329066860560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719541) (lf 9298122878036193493036) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 140748495216676) (lf 6510338135) (lf 6510338135))) (node (node (lf 22541666230281) (lf 3211609) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 6346391615862070296604) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228243487) (lf 9298167918430513791028) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 810737553593761820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16040583343) (lf 92369580261406) (lf 16040583343) (lf 16040583343)) (node (lf 13490512009) (lf 8855401037858544992332) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327047) (lf 918833290969448500) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702591025317) (lf 8264952085320225423400) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1130494775464869902) (lf 135804653068487) (lf 135804653068487)) (node (lf 860217) (lf 130855172161606) (lf 860217) (lf 860217)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 105562780467216) (lf 55528357437477) (lf 55528357437477)) (node (lf 516157) (lf 8265006131814288850990) (lf 516157) (lf 516157)) (node (lf 876647) (lf 1044936279022436408) (lf 876647) (lf 876647))) (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 8264916049926136627228) (lf 15637749897) (lf 15637749897)) (node (lf 17248559295) (lf 117659958689846) (lf 17248559295) (lf 17248559295)) (node (lf 132506789159081) (lf 8560117987306438590472) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611218065) (lf 9297969747952281223198) (lf 11611218065) (lf 11611218065)) (node (lf 112713566560397) (lf 8855446079352376918102) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 17181081620) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171532423) (lf 1008913531800387648) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 109962437656616) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256201) (lf 1130537656821645332) (lf 6510256201) (lf 6510256201)) (node (lf 141304224719037) (lf 17181868148) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 8855401021365870575662) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740152582155) (lf 3424633) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 918844288368394372) (lf 1008911876090396736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129722466349) (lf 6124985642184786214924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 1008913530189774888) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 963857187447930910) (lf 3691421747) (lf 3691421747)) (node (lf 1843405) (lf 10402988040) (lf 1843405) (lf 1843405)) (node (lf 8389566549) (lf 101166076067876) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 123156241842260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 138549740404776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 15570526312) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 8707908129171172032550) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 8264925054926368129048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 10939924496) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8265105201110486532124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 1008916274136907848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127393965) (lf 6789140486433576091660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 1080958479508570156) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 8264916056523206393896) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 140747891343368) (lf 5839167571) (lf 5839167571)) (node (lf 135805995245751) (lf 17181229094) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 5829873768000938803216) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 7527172396562072010796) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 2097275) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 8707755023276515573828) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 999903581552459926) (lf 8264925050528321617936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719513) (lf 123156845821996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423))) (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766217) (lf 9297870667660967264284) (lf 11342766217) (lf 11342766217)) (node (lf 12819292335) (lf 138550545711156) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 918823944650850332) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 8264916051025648255006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 9298167931624653324364) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317723713640) (lf 9002758783581515202574) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 100615582834835) (lf 12080930868) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 8264961092519480180776) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 1044920335231418382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007723) (lf 130857453863016) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 109960827043856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516139) (lf 9298059828740921819182) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 1130537659237564472) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 7527055294175667142684) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 9298239977124063477814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 9002893888271801679880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 149534722326536) (lf 89620801552414) (lf 149534722326536) (lf 149534722326536)) (node (lf 16174653585) (lf 864777995511398430) (lf 16174653585) (lf 16174653585)) (node (lf 15906480269) (lf 131955757547606) (lf 15906480269) (lf 15906480269)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 7895918115861830975622) (lf 1080973869248479267) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 963862685006069800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696345) (lf 1130537656955863062) (lf 696345) (lf 696345)) (node (lf 9445872513900345000124) (lf 1153012775078117412) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 8264843990133075312664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2056347) (lf 123156980039726) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 1130537660177088582) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3375485) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532865973856059404) (lf 900805693018800156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 8559955859918876213260) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 1135014319756378152) (lf 1220629) (lf 1220629)) (node (lf 7717937171) (lf 10603888670) (lf 7717937171) (lf 7717937171)) (node (lf 1974473) (lf 1130494775062216712) (lf 1974473) (lf 1974473)) (node (lf 68727329169461) (lf 129753378816036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094446217) (lf 688195) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 7527082324569524437036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 15972810779) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 1153029269094957112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 8264961083723387158552) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058221) (lf 7896125296833490157620) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 819744752580083736) (lf 112711552835717) (lf 112711552835717)) (node (lf 61027123585063) (lf 9298167905236374257692) (lf 61027123585063) (lf 61027123585063)) (node (lf 40136939708425) (lf 8855446071655795523656) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 9002839847275296391180) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 6641611585233067819048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 1130494775330652172) (lf 7852433477) (lf 7852433477)) (node (lf 135805928128694) (lf 129754720993336) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10478164998020038606860) (lf 8264843985735028801552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825655833) (lf 918828887621337132) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 828752501791981604) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 1153049061109858372) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8264952072126085890064) (lf 303139) (lf 303139)) (node (lf 101716973658265) (lf 8264952088618760306734) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826975) (lf 1130533259983028262) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209028) (lf 3539297) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402121) (lf 756690504942682140) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 7527172402059630149686) (lf 1581121) (lf 1581121)) (node (lf 7047274537) (lf 6125057697579801018376) (lf 7047274537) (lf 7047274537))) (node (node (lf 10671480971) (lf 1008895937198424092) (lf 10671480971) (lf 10671480971)) (node (lf 16174669997) (lf 783713202218582046) (lf 16174669997) (lf 16174669997)) (node (lf 1679563) (lf 1080981565829988436) (lf 1679563) (lf 1679563)) (node (lf 16175194345) (lf 1153003977911222292) (lf 16175194345) (lf 16175194345))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 8265006128515753967656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1130493676355878932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 9298077826646756917264) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 95667980976156) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 900825484228100160) (lf 1630403) (lf 1630403)) (node (lf 109412288176133265261412394) (lf 1153030365385375752) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187983) (lf 783718705078321192) (lf 1187983) (lf 1187983)) (node (lf 16174817425) (lf 8265042151815214858270) (lf 16174817425) (lf 16174817425)) (node (lf 1663175) (lf 138553498501216) (lf 1663175) (lf 1663175)) (node (lf 16443662547) (lf 130851950936086) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 11274977320) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792315561036808216) (lf 11141341222) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224686273) (lf 1153029267752779812) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 7379454317788934766616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 1071984265065775208) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932933) (lf 3473789) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906218155) (lf 8265060165114212745244) (lf 15906218155) (lf 15906218155)) (node (lf 98531217821732469624815622) (lf 123158187999296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623227781164) (lf 107761535320076) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46732801155093) (lf 819749701120606252) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 117658348077086) (lf 12282388627) (lf 12282388627)) (node (lf 1974417) (lf 1130511267736879112) (lf 1974417) (lf 1974417)) (node (lf 138554908754148) (lf 17181212708) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 16375832692) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 9003056044246666379320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 8265060162915189489688) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091053) (lf 1008905279020630068) (lf 16980091053) (lf 16980091053)) (node (lf 7986864231) (lf 81372987424776) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 1008913529116033048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 138548935098396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7047028805) (lf 131954818023496) (lf 7047028805) (lf 7047028805)) (node (lf 62129856897071) (lf 8559964868217642598414) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 810731505810817156) (lf 95668451049518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 8264925063722461151272) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1130533258238197772) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 17181376568) (lf 974965) (lf 974965))) (node (node (lf 846763051944411276) (lf 711647911599128592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339638497305) (lf 112161729380396) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 891802896575283236) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 9003056051943247773766) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 864792845495992472) (lf 8264961095818015064110) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821469) (lf 140754334040102) (lf 17248821469) (lf 17248821469))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 6641602571436743295004) (lf 101716168319113) (lf 101716168319113)) (node (lf 175926223028284) (lf 112162400469046) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047028777) (lf 6789149491433807593480) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 12953444497) (lf 7527082316872943042590) (lf 12953444497) (lf 12953444497)) (node (lf 59928551661581) (lf 15033172052) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177961) (lf 127553281785876) (lf 16175177961) (lf 16175177961))) (node (node (lf 100615985488019) (lf 900825489529700416) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 1130512368053829652) (lf 6510272585) (lf 6510272585)) (node (lf 14020088513050138345532) (lf 134156391448686) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 9664364560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564843) (lf 1080959575597416494) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1098986071620747332) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 9297969746852769595420) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 918839882737614912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722712141) (lf 1153052355618258952) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187977) (lf 900812295390167080) (lf 1187977) (lf 1187977)) (node (lf 1080969475363537040) (lf 7896125284738862252062) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1826959) (lf 698136016694919176) (lf 1826959) (lf 1826959)) (node (lf 16309182643) (lf 1153022669743390742) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 1080976071694614604) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 9298167911833444024360) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 16845832248) (lf 778315) (lf 778315)) (node (lf 141304157569216) (lf 8560118003799113007142) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 8264916047727113371672) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107765) (lf 8265006135112823734324) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 140754334580840) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 131952334995523) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218149) (lf 1008892084881096732) (lf 15906218149) (lf 15906218149)) (node (lf 127008023060679) (lf 918844280784126024) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 130851279847436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840614172431630340) (lf 963864884028997667) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 9298239963929923944478) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174915729) (lf 1098963530357309448) (lf 16174915729) (lf 16174915729)) (node (lf 1135041812513980596) (lf 129753513033766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 1135039058432458864) (lf 253979) (lf 253979)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 16509788278) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 1153051259327840312) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999369) (lf 117657945423896) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592303) (lf 8265105214304626065460) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 1153003977105915912) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 12819226791) (lf 7895963155152276619294) (lf 12819226791) (lf 12819226791)) (node (lf 13490512069) (lf 1080976068271833164) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 101164599672846) (lf 16175194343) (lf 16175194343))) (node (node (lf 17044108140563) (lf 1080959579020197934) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 6715425583125804515368) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 10403037198) (lf 65426780905495) (lf 65426780905495)) (node (lf 974905) (lf 135253084520516) (lf 974905) (lf 974905))) (node (node (lf 8117414155484147122316) (lf 92368640737296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543145) (lf 1135001672419541036) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 1130534359360454692) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 1153051262549065832) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 1153056760912593012) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 8855211853688846254096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974313) (lf 117659287601196) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 140754334023716) (lf 6510338079) (lf 6510338079))) (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 711654508668895260) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040452239) (lf 7527046288075924013086) (lf 16040452239) (lf 16040452239)) (node (lf 128106595147913) (lf 9298122895628379537484) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946281) (lf 134149948997646) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 98966985932852) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 9297969753449839362088) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 828747553117241358) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338862825528) (lf 135253218738246) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 7527172381168909221904) (lf 55528894308389) (lf 55528894308389)) (node (lf 499763) (lf 105564793733166) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 1130531062167699512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3195245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 8855211860285916020764) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559225) (lf 8855446061760190873654) (lf 12953559225) (lf 12953559225)) (node (lf 1080992019110461640) (lf 8707691939896383438856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1224988445433233416) (lf 819744752982736926) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16174653609) (lf 98966650126366) (lf 16174653609) (lf 16174653609)) (node (lf 14832738501) (lf 9298167937122211463254) (lf 14832738501) (lf 14832738501)) (node (lf 17248952553) (lf 1153022669609173012) (lf 17248952553) (lf 17248952553))) (node (node (lf 118209782210711) (lf 1080969474624847936) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 7896125290236420390952) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 1107970730417373204) (lf 794709) (lf 794709)) (node (lf 139104664527037) (lf 17181884534) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 9298239956233342550032) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056371) (lf 117659421818926) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349))) (node (node (lf 42332338626571) (lf 3449251) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068316684945203691532) (lf 864776895999770652) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412634141899923931268) (lf 1080969471202066496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792429613) (lf 6789068428839538032652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1008893184392724510) (lf 3557187603) (lf 3557187603)) (node (lf 1974477) (lf 16845438984) (lf 1974477) (lf 1974477)) (node (lf 8389566517) (lf 107763145932836) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122774184073) (lf 123158389325908) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7895990184446622285868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 16846225512) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 9298059832039456702516) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 734172511369134104) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 8855401011470265925660) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 1135017065582329928) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 7231871351402665394188) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657349) (lf 1135001675037114412) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 8855211866882985787432) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 140754333794312) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 107764488110136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 900814489111822380) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 2097403) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 9002902928456405270596) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 999903581552459918) (lf 95667175669776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107875993) (lf 131952938975276) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637749927) (lf 86871887822876) (lf 15637749927) (lf 15637749927)) (node (lf 12819292319) (lf 7379562420672666271798) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 89620667334684) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745468585) (lf 9297933719155262193694) (lf 11745468585) (lf 11745468585)) (node (lf 15638012041) (lf 123158993305676) (lf 15638012041) (lf 15638012041)) (node (lf 202317723697256) (lf 1153012773601722382) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 118207768879251) (lf 864791194952532022) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 100066832859176) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1098963530759962638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 134155988795496) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 918813494458548240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1130538758749208632) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7181033515) (lf 783712102706954268) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1080992019110232232) (lf 1153029265873731592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 963859941058854942) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953395345) (lf 8265006123018195828766) (lf 12953395345) (lf 12953395345)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 107762206408726) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 1080973872671359048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 1008898681950863400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794697) (lf 1107970730551590934) (lf 794697) (lf 794697)) (node (lf 9445872513899808129212) (lf 8560118002699601379364) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 711652309645639704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 109961632350236) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504451858498) (lf 117660629778496) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 110016382146554406048989228) (lf 90169349013516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29138736029715) (lf 11275624488) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 8265105202209998159902) (lf 12282405043) (lf 12282405043)) (node (lf 1646737) (lf 828747552714588168) (lf 1646737) (lf 1646737)) (node (lf 112434676543674628493180980) (lf 130852890460196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 828746454143238280) (lf 1597524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 7896017206044386557996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 8560181064089500958776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058205) (lf 8265060178308352278580) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 5534662808028219293704) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 864780748853870616) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028807) (lf 9298167929425630068808) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007367613317292) (lf 1153055654421626892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6641530511650192507012) (lf 864786796906020910) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7379481348182792060968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 828747552983023628) (lf 5704818709) (lf 5704818709)) (node (lf 1112522164304265398) (lf 130854232637496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 85771570872336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 7896125292435443646508) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 1130504672546062372) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 1153052359644790852) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 9297969740255699828752) (lf 319523) (lf 319523)) (node (lf 106115288604825) (lf 98967723868206) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 1130537658029604902) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416524453) (lf 8264898035527627112476) (lf 12416524453) (lf 12416524453)) (node (lf 1441187619047702584) (lf 7896107283534492270646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 1008892084880957468) (lf 11745222795) (lf 11745222795)) (node (lf 12953444521) (lf 7895990176750040891422) (lf 12953444521) (lf 12953444521)) (node (lf 13758980235) (lf 14362001492) (lf 13758980235) (lf 13758980235)) (node (lf 17248952559) (lf 90169885884436) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615582834823) (lf 1080963977066709046) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 8855301938875533361192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 1130494775867523092) (lf 6510272597) (lf 6510272597)) (node (lf 14020088513050675347548) (lf 134156257230956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 112159850332176) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548459) (lf 112161863598126) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 1044942876092203076) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 7527082315773431414812) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 810740302842593320) (lf 9731940489) (lf 9731940489)) (node (lf 864786797510852752) (lf 9298059819944828796958) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1827015) (lf 138554572243056) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 134150485868566) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 13423370312) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091751) (lf 8265105207707556298792) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 16845684774) (lf 778333) (lf 778333)) (node (lf 141304224555201) (lf 1153049058962374692) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 8264898033328603856920) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389140541) (lf 7379562419573154644020) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 9298077833243826683932) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504384708614) (lf 9298239982621621616704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 108861046964236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 8855446048566051340318) (lf 16308953267) (lf 16308953267)) (node (lf 16174915785) (lf 1130512367248523272) (lf 16174915785) (lf 16174915785)) (node (lf 1135041812513980596) (lf 101166210285606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101165338640520) (lf 15033720928) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 16846323828) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 9076843020541638803512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 963853888913047576) (lf 31338833158153) (lf 31338833158153)) (node (lf 16980091037) (lf 1080962874132299828) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 9002677715489687502856) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582794) (lf 1080953530968047640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 6641584558137745408030) (lf 11745452199) (lf 11745452199)) (node (lf 4899512329) (lf 138551887888456) (lf 4899512329) (lf 4899512329)) (node (lf 1648379043718709350) (lf 1153003977508569102) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 810733704834072708) (lf 963865983540641827) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 8855220874082240544808) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 1130537656284774412) (lf 7986667591) (lf 7986667591)) (node (lf 7986913337) (lf 108864805060676) (lf 7986913337) (lf 7986913337))) (node (node (lf 990878240020267148) (lf 8855148803294062952464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825639465) (lf 963864884029325356) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 1153049061244076102) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 7379562399781945344016) (lf 1466531) (lf 1466531)) (node (lf 833265998702641304) (lf 100067235512366) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140752589668572) (lf 882806692436803640) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 7527046286976412385308) (lf 128105521160357) (lf 128105521160357)) (node (lf 175926223028280) (lf 1008906378532257846) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807456308923179341512744) (lf 8560036922513145774088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745353871) (lf 756694358199435294) (lf 11745353871) (lf 11745353871)) (node (lf 16174817455) (lf 810734799982854174) (lf 16174817455) (lf 16174817455)) (node (lf 12249124504285601153092) (lf 1135039055815114836) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17248952557) (lf 129752305074196) (lf 17248952557) (lf 17248952557))) (node (node (lf 118208171532435) (lf 918839888039215168) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 8265042157312772997160) (lf 31339772796967) (lf 31339772796967)) (node (lf 794711) (lf 1044920335634071572) (lf 794711) (lf 794711)) (node (lf 114852565098911132447113276) (lf 135255903092846) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 117657408552976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564827) (lf 1135002771931168814) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3539315) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 98966515908636) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 8265060184905422045248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930564993069) (lf 1153055654153191432) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1543675923) (lf 918826693899681832) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475363504272) (lf 8265060166213724373022) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1958031) (lf 698139315229851656) (lf 1958031) (lf 1958031)) (node (lf 2007157) (lf 1153030366324899862) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 1135019267223158860) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 123156577386536) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007711) (lf 13154607172) (lf 1007711) (lf 1007711)) (node (lf 141304157438144) (lf 8707691956389057855526) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 94568200896536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094009373) (lf 9298023803242437673012) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 918841536031588368) (lf 112710479093899) (lf 112710479093899)) (node (lf 12684992653) (lf 1080949679992766492) (lf 12684992653) (lf 12684992653)) (node (lf 118210990497927) (lf 8855355999663247949896) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057627309) (lf 134149814779916) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840616371656237060) (lf 963864889196724268) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 131951999451166) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101141137) (lf 1130537656016338952) (lf 15101141137) (lf 15101141137)) (node (lf 138554908639412) (lf 130853024677926) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 31339772813337) (lf 864785692092792876) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 9076897063737167347768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440740) (lf 8855446045267516456984) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 4362592287) (lf 8855401024664405458996) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 90169080578056) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 756694358065217564) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 8264898036627138740254) (lf 11745419407) (lf 11745419407)) (node (lf 128106595147973) (lf 1135019264605585484) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 108861181181966) (lf 16040943791) (lf 16040943791))) (node (node (lf 17044108140551) (lf 11678277678) (lf 17044108140551) (lf 17044108140551)) (node (lf 103916265447573) (lf 7084360464600666636328) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 16845488142) (lf 135804116164807) (lf 135804116164807)) (node (lf 958569) (lf 17181474884) (lf 958569) (lf 958569))) (node (node (lf 1302559) (lf 6641602564839673528336) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 11543412780) (lf 4362543129) (lf 4362543129)) (node (lf 14832738461) (lf 1130537657895387172) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 9076897090125446414440) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p29554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d43b751198fce216443f90d88cf712c433d857709a90b7e16f82d3089d445e8418876a22b222441551138d1222dc888c63b0e05443e41686b30e0e216445886f8a21b18ec3aa50c1895e194c2b684be8b2712d428090c08b2316442e68592a2171ccc3338640a21315bc25f502f896640ba870c045003602e4870844ea20f02443f2c8890fc90f56346806d09c90f4e1e9843b07a9230e01e812f0ee1214610a88508fd7230c3f548af801a00240d54801801206b21cdc8af10010e5e1cd8435072d441630884d90b15420603c9080a20700f4053801301e944060e181bf1e3143fe87f91011e9609dc7b5510184f609f47a250ff9d123a0c13c8e7e8ebf3e947aa836b1e491d6610c804704751bbe3af862d0eb11bb6377862b0dd943f63c485f101a6426c36482cd21f7235441dc8b9107520f6433883ca1f302dc07850f78e661d5a87ac115004943ce1dd83b5089d43c624683cca1df18a43158702a1db034c56a422d842a00cc162822ca1d705040ba50e9816e04823b8c0b701e91db63b686350ee141460f090510bbd439e10d82678d1e099a106c6150419215e218886710ad213e463884e841f124410750e58ed61da41e5858c83f7077c0fd50e383ca077c07950e186ea05ba86fc21d0566009286ec7751ab921d61d182528f931f843e4887509a5436e00b8640a1b319fc269c4b109a5130e25984c2860b0c143814fdf8efe1e147ef50d7839a108a86ac4b100ca1352460c8af1181434e1a7844ea1a301340b850cf84361a2c32050cda0561f8251dc0672145284e51d8a170e8a284a51dc7470e9228ea40ec81d2197232c3f150c9a0562272863c87511921f82862c7731bad430e71683651b4940963c49024a183010c26450bf8c821e4439c85dea17b013426450bb8d021aa285cc43110b6236c4294b9788fa1262462c69d172d1f663ec88c4a16f115c3cc44bd895e12f2267c4b1099d42d6464887497170e8c5c550b3842a08b23ccc7890f3142c603480a88f2f1e243cb47358f221cd2857cddb0ef23712853c2d5089d1cd639a85de90a30d943258037045d209e41388c910a1428e15880bd024103ee0a0817081ef03dc00580faa067123c819509d88fa428a84dc4610d921e727acc619093a224444988629dff078410647af8be21b04812429d8bfa1eba0bcc78f0f5a1ebc39986610c8105ce0b9800d02f102c610c80410cd20e1414e8240815f02c400480ae9de301a40574803809a13123e6c5690a7616323e5c0070f9a1f2a291c0bb0a4603d2040c8c7100501f610d83bd05260992028c05500ae0164029805100fa3bfc7988f5905fe086c8558f8101021a3c7c3877b1ed20a2c1de825e810342ac7c0821b214e099c7b483cb0ef63e1a03fc64b045901f602a805300fa14ec778407d80fe01f4040805700a6014484d8691214e427429d90ab215e3c0284ec691214e0bfc84e90af8f0a3bf2853c21b215d427610d869105fe3c04281828f213a429a857c28b077a099284ed09d04c942b63438264a157086c343828f04c50c2605e8309024142a61ab844ea14f12d4281868509c942961a783cea147115c24e50a1857a0cf284fc141035d42760cd8a54a13714ec77d50998ef23c0284bc4b30996150c26447fb91961fea455c8c91155425629a85378a6e16042ef508b8cd6013c2634871911221c2818c72920612096465881c8fab1f5441240c183ca0302443c2fd05ee113a40cc8af110d1f7e40c86190fbe2252408d08b1021424e3478264a123086c133508f828e06aa846c1410355405e2fd9016a117236c445507da0fa1862107c61503c2047c107507b83be41ea844c21b0d22099a83cc1df20f1421e43787fd915e1ff2454c8c3115142163c787aea107232c43550818d22099283fc807111920de4688836a0fb4084446506f83be41ba83dc5ff20f311a40fd507790e2222441150758bfa14ca442c86b1196221280cc5ff203141ce42488c7101141be300906ea0e321ac465889ea0df11dc0fd506d8e8e11743cd506b9092231c46950698d061a9a833c6290ed51ac63bf87831ed51abe35786290d6141967b887851f1d418e1fb82231e89233e40688d6916f1a243b547d7919e1b0c3eb88b50e1d1f6e3ed88b6a093117c824505988b64162830c4430619417e07581faa0bb087410f844ea0b71e3c23a86e50f6140d63c49034a0b31e242fa87470f35415e23d9038a0ab2174403c8d1100d414e81f84988feb218c09487dd8fba1fd2828c1490419413e42e884791a2211a826c4b70972177a811d0230e1d412e36182cca09317d4361879ca08f0d3c822c2b108da113a821c1db0bea07aa820c78907e61d1c24c8799207f408442e503d88de05a40fc503b83f607dc2378174a0730d141d75037881e075a81ac5f50f3540ce0f08193041940c6151833ea05f199c264502d903640ae464882690cb1f7c43248978f92225c31348439172210a41fc8db107d40a60a08024a04f078410750258e161e74811c8b520432344467501f83ba11fc24e8205203b216c80dc8db102140660ef80ef202f11cc0fd501588fa404e22a81db093a033c43181ed101b1f74406501183b6033c0f6900f8252403640388d10fdd128631d862b08ee18040fc87b102d21d6a0fcc1df03f1127e2508425093d402e0ed85e908aa07aa804c0a503b1) (ReplayFast.packedGroup 6 0x1ac14680a6a3b7185477f51d98086143405551d782d211bc8eac5ff03f1474e339827504a147463f187e1104a40ac11790b304a2094c22c835f055a1204218884d075d473e02b827522d50c2e185868b2121459e031916685af0b5c35cc6b9238d47361a78390a3970ae43205117a22e44fa8e4c6330dcd471e05c82ba8e231a0432c87110d5147162ff91b4916322c412a47158e2a42ea8e1c2e70675470632c86a8a37f12ac1a043b3876606ba8a3c061228d46f62558f54a32b00f48ca51bba16a43628dcc653097d46de021865d098d46d623481f8a367122c10451b1891e08228d7c351029546b614a806b0155455e3419156a35717fc0fb51a9a22e13528d3c28d00d643928d2c7270d5d468e036906ca343197443c45178a2e03026facdf51bee177a8cfc6150415465e8c486490072227c84184bea317406c10151898c921a7a8afd115223945260a090e0a2730364012510b8c1e409a87ec5fb03ed4396180868b04c5001e3fe8006a1c306b40d790bd891e426e30a9026a1031a44272506d8d0a13923d3c6610f4d41960dc9148a0bf41348405057896642f2825c1e521c1412634790e484cb0a2c13247af8f121eba81dc1df2075404622f90108f4b1a243d248db88c243f2250c79309412346230904a8d631ac483248c9807a465a463c067231522fe340915e9173196489c48a38966442a44dc717060901fe10a807e91271e2484d41eb83b607aa100c1dd040108160ee8204912317fc82f479f8f121e7a118c215046108ae10a822a845f085411741ed83b607b20f7c1db03dd07a60ed81e891130f6c82b420783ba081a101c1dd0405095610b8254849b085c12644d589621352128c21704a1093e10b824e91031e24824487d8f1241b23cdc7890f35135e25884d68f3b1e243ce486789ea4622407c867101d1fde43387f690b3224c44847d390b21f4a3f3c8590fcd1f4644487d090ab222443e4833917220ca3f9c8b90fe5212646388489063231c418443191a210c2425c8d111011ad646d86b48f9f236c42547c791921f1a398c8bf0e611ad645186b48c4f226c313443190aa10c2003c7cf000d1f1e3e380068fa31f4400347d38fa6001a8cec63b0dd144fe02f913ea23b019488e43d5896a0f5289dc4f1227508b6328822ca1b3019486c429d8f1e0a72428c27910a1200e2598802861301c4184501783be405a0a5c1e302950aee10e82ba84c7086c1314261843609820fac1df03e907de0ef81f683fb077c0fe42438432090a120c219048108f610c823c847f086411f425f8436097a262c4b30989132e25984ca8f5b1e3c3d647ab8f1e1eaa3d4c78f0f51139625a84e486b3087c1ac456b897215aa11dc2190475082e0f0820a84230784108420983c208223d8c78f0f6140d62319034898f12cc26343cb80ea0f2a8b0c68d22c101f603a807ca27b087489e514380e2450a844c0792111422e259908aa0b717f482d519b804a18dc1314ef1851a04cc7785199831600928cbc2a1232b04dc0535193852245928c8c37b089d463e035821b051a0bfc131518d8cce164a8c5c2a10266029a884c4f52211462601c9108a30f05bc00d80f0a08f1234823518586b605d2416c8591059451e1399146a3070ec422750c98d121da2849d0c90d3d0f2e10d83cb212546063e58876a2ff17542ca517d8c22163a082c2e7020945ee10d83bf0d1e0982132c21b04ca098c1d88886a25b086c8965109895e19248845179851645928bbd055092d459e2589166a1031cd42ef81490ad51e9688887688703086c03c86910516420413183b1110e0e043d286eea2eb085c1778250897f12bc25f4253842e094a8a3c2170ce6451a89ec6b9227945ce238844ea2e30a2c1de84208f9319c43e4516f824a023a133c07504360f2c133516d8ce2134a8b2c21b22c945ae01581bf012145a608b8024a2cf15e426a5165877a4202896c68f2259458e4358090a2bb04fc0dc81888b0b07348ae457f8b0a15fa8b0c4b500ee1624272515f854a232a002c0050209232e38a86aa914f232c45347e991921fa28aec03f015922c641688591161132625980490991214e46d8853086144be342912ea2b704fc0dc856f007205728acc46d0731455e3998768a2ab1fac89f5153811a1f9c42c887f09a312c42685151843642028a7c1c7015942b610d90ac812b019404a4879896613223f5c1050fd621e28a6c65b22971a0c35446ad8d0e0a5428686aca29300e42b7813f097e062443487ff91921ffa8a3c3a104a5451617386f886ff0dfc1ba844e812b19ec88a8094a233016488c8090812b085c04a43bb8d661b3a1dac3b507760b7a106c20d21d1450e17f90aaa22b445443e51418036003407845258a5e14942ef512f8cba44ba2bfc57f0bbd44fe33b84d2a27b0be416a80bd057544ee02c867aa2730a3c89bc71d0d510f261e283c9089d429e27f86aa9133232c44c86268f4f1b9c37587a7214d44d610d82648d5b1974356513390d60232898c3870eb521d610b8057012b19f443a40938d6e1baa000c09300020252897c4ff0d4d44b61df8264a25712bc01784bea13f072484f510da21a1b9a894c8071025432e15c844e90d7432c435512783e205da892c02f2181448e10b867d0756094a890c687051e447e39386a8a23b085c33f825280fb1a1c03e511b873a)) (q (ReplayFast.packedGroup 6 0x4d8e32282750d3d4d862fa84630f394d7e80e849aa42701e4909535d90762182003c00702b938ce0dd857924bd289e71984f5144d38ce71984ef1c6d289e2748e4494031c6c35449e9944e27a406b8a00a6b71a1c35442938d0e0a4c354535983ca07842a78120a68f012c9a353578cc614a404944d580b213529aac38f02ed433e35b90ce9be3016413b8df0a6a709c46f8c1c30121000611688230fca00026a9cd53009e010c6a44d539aa601046f853518d0e098a9a7c47f09354d361c2823ca697035c0f65349a0de011499241a5833e06940125347871e4cc23a8c7510ea619029a2c48f0c26069c77f53438c6a18a43ad5341891e064c104533f8c260654105533d8c26065477f533b891e068c10453398bd24cd299bc5e9266a41fe83f86188853199c8f9887901d607f2167c5d50b9e163a165c2cf08520b2a8bfc61122fe150299ac45f019e07b2389c5150a65024e3898092a66711dc3d652e18c024b82992c60126494b7e1f992dea0d7114c9724371a0d60dc2998c66904854c9e3009326a65f18442718540a60311bc980532d84ae0f4a629c3f307ce314a995c19903ad4ca62fd903ca64f05a4992c47703f14c8e23b906f0a5a0a72990c74708c21b0c3cc88d311aa212441d92ea8f9f1f3c42252fb8bf24bea98fc68f04c14c762f3887ca5471d1c951531b855a236a98cc56902954c5e244833aa62b088c1fb869909563eba989d2e5185d4c4601f80aaa61f11ac3db926aa61b11ac842530b88ca104c256530980e2097a983c2ad0d8a035c166530588b2088c1fb8370a6071464060530182d207d297fc665047d4aa60a692a8a5fb1edc3d6908524af198492b86eaa5f71edc84251118c6a444297cc5f10f394bde3628ce2a5eb1cec18552f390a620d416452f1818617840fd52ef8cca08f2976c24705e14bae11182c906db10bc1b642f3855a233446a883f10761f6c17982c904de1c22974c6690cca1ec2973c0e720f54b9615682cca5c71b242f8879ea5c311dc84248938be2224a96fc74908a64b6c42e8499085a10ac166836f109220e296dc837108e4b6a96ec49908560dba96dc2cd085e0dba945d28b10b9042e28c810aa5b3096c87852d78fa2189a96ac3ef172d4b4e46c92848f4b0f341e7819b0f494a6623a9298a5a308cc1c8410b82160302967c66310f122263e7876311114b36829879aa5971264964d03f0f394b1e2fc87aca58b17ec80b81f9008a03740b08024a5870d1495cc45d25714b064278814a53317e494c52bf8d16098295ec89910ed4aee23992baa5331ecc94c52bb8bf649da566c5a715994ae61b7884911a61e6a95bc6990e1d4ad620b809903ad4ace8118796a56341bc30082e121094abe0b48394a55b21241b852ab81ca41ba954c73f07294a9e07281f4a54b182c30f52a38e92339a950c4e30332164294fc60d0c3d4a761fb87490d323f5294dc7450e8e318a94cc6dd21094a5e2f6887ca52b0e1c37752938c1e40ca948d0fb059149f6248927ca51f1cd43ad528d82a207aa945d02110f94a262f687450f354a1e2de8520a50b1d1481a52838d922bc2940c5fb236949fe160843083df055c0f7527d821e442a93dc68704c149e6334823ca4ef03940fd5275809608ea939c65f047949c62fd9078a4df08f411d86290012098a936c5fb03f549ae243840d095949a606980ff24cf0814932c12924c71fcc40b5261891a460c186525f80ae13c433f8091218e13528d1c5072345429e32e90a6a4bb01140bb81df03e6177a814c06f2051496e33f8250a2e71d6c3aa834f22e50c2e0a1835880a301c41854001812201440005259805e070c8b1d163218146e632f86a8a21300ac8b5886b221115ce2b991b8a24f0114893817720ba44e292bc63b0eb5495642988350599494e32e9056a4a300ac27b91f6a49f011c11f5233809648ca926c613204d492e00482408e6f1cdc1ac5127808a449a924c075077a44d2923c04b0cd20e3c120452f8a5e0124262524590ba126a921c2bb089d49060178090a47f18ec315875aa44b0bfc912516f8052014c8b7523d82820e0c0ba523b852e0e1412052398cd6013c43c5235895648d291bc2ef23a548d614583408a7b14f42ef44c98cba14242644289809e0a228f9c04d205d0a2614491f2a4670a7c32f923187060902915c367245548be32d86a6a45b195c25e521b8cf200a4092921aa457195411752298e521aba913c34f07a1489609a833aa447139c357522182823bfa90fc67904a146ee8dd87e0a43b01e4132521b85de023c8668250a43304ec3948340a42f48541328629048208fc1b982d1110e113c1db825ea42b0b641be823aa4271a44131521185a2113a907c303094640c2906c029024a209e029913f218e0232056c06b0159100e4138402a0e312f4838869ea41700e41b2822ea41301841d08252a40f19a41205205869e12341e852038b86163a900c629047d47fe0c7814aa3fb01a40e580aca3f7197c11f45938cba164a8fcd1f5045547de2b784bea3eb46ec40d50778cae42cc83b84bea3e71a1c32f913504c60904823823ea3e319ac12051ef8e521aaa8f6c0430a1602aa8f5c66b047d47a602184c4a3cf0b6c11f51e580d2072c0535181896246048b351e3808208ea8f0c039095e04fc003915a8fa71f4c43f84d6a3bf20941f0822ea3bb) (ReplayFast.packedGroup 6 0x11fc5df8cab1506095c5ad834f1c21408e360902325894be666a845707b2127c971c85d20424a2468e52c58d824be2958cda91a1d4abe2fa9334a55322042fa88cf26694a363618f9aa4ef110c172526985ca0ac419f46fd81a60b3237dc6fb0dfa1902931c46f03f1496e2429268a42f0a1490b4d8989d636220aec03702b91aae28786aa9adf19fc6b747ff8e421ffa91bc67326c548b602b93529be313c46f8400180660002884c4f522114876348921ca2ab017c8aa521b80ba486a214c6670851134e02c84d2a42b0fdc990520b88de4aba8fbc475256147ae22d928ca39f13ec8e751e180ae48da83bc03b20ed0ece01c91f6828f051c1d946b58f1a1ad2398c78b0e61474e22f90da9c07118c7014d7b80da35ea6aec6691ab946de01d922ca363019492d51a98cd24d32853c685214d449627b91248ae700e42b9516588c24b8a8adc47324ed454e14b9214a26f122c885504188ae41027efc7791fbd22460ef88908423185410842e38cca0b8a6c3c37b1b0d35e63338d78a26712d49b3512d809e47aa88ac46b25f544363009332a20f14348db508180f2420286ec48b26790db61b682c6a1b717cc9a550af8be6126c82a934aa12707ec9a480f4a10f118c2fa8807204207ac9549034a0fb095c8784e5988a6125a214c4c30bfe10a272ac5ef266936a62f98da88423124408f82109c8b11cc9624e4181ca4c0271ec3ff093d38de0d391b09c570814931812a800f02d401880069c3f185470dc111204d38460c9848f0799382622b92889c0717d40f64df9958a03446594ded82521fb43f7901b10964a1c1024de98bfe07ea6d7c6e5053936ae3ef82049b5303440f64da78b4e32d26cfc5e50c3136661cf82f09b1f01ac14680aa9b1b010414c916a85c7011c17182429b1300bc32486711b1202443f187e1210642d425f859b09a93626338802f0c9216b42d191a9097d05762b8836b02b9361e0a187369b03015c8e94d7b8a0a4da26bcc04d099535ce01d8657097d1aae3438295235a15743554d6fa2ce44549044d658cc244326b0cd69024a35f26aec2972699356684982509aa70a8c3574d4f8a720c326a5c03b0cae42ca6a4c01921b5350e2a186e69a7f34f40de9107104534f632b920a8a63198c02485309a73055411745318a62132a500c6490979274683e879c9387011c9b941058cb22802002cdc9020a00123ffc7a10ff312ac3de4105820a1fe43ff8e030ff21ffc85782690e3a352435784ab0a961f0a3ffc2690cb20b7438e87ff0c661bac413c5430d5d1ffe32c91368ff309a49bc41058e3a0414857865904d21aa431a87550f423592082d0af0e3a1964134914b21ba3582002cdc9215e09a408280050cca0b749a687f926ca35643bf8d5c8ff33724002866504d20b7411e835b020a4d348b5804f009600240238221215e174c2ec8d4f0fd244b42c787f913861ffc6c68d7b1b1e362427d88272249270e6d587791b5d1ffe3ff857b1cb239046d3864924a2209e843915a8fff27444138da70ffe35e2413c8270ef2367a413c7ff0ef235ca3ffc053016a478471b877f1c791fe62e985d90b1e009c6a98d3f1a72350c69e8d61095e456c2b7813f016a016c2bd87f913861f1a002c0051c111fa60388d4a831301c49be4005a15e38444138005001201c46c081890246049470d8d72831309a408290af1c22353c6d48827000a01e4722857909e237e401681bb00aa454a002c269020a42bc7088d4f1b52209c6fc802d037601542e985d9225a39642c78d6f000a1f8404684e709e2420472240058af606ec02a8269216a1fa43ff913b1c8a484c8a882e705fe0e746c08005031135be8578e11104e077c091937d1b0204946b982e10a5a03da6a7c1e30ba617640f0807507960ef48b2858b0361352e09a937c904f09ec6d84105a15e041441393812719209e6a793831ab104168578d4b04d245ac16e804b008e0024013804f21ca1c8c9128d45215e352c1348d871bd2014c6b78e251ae638dc27b81c3016a049404688270fc239143f48105242535be02984fb04fa36646b78e1f037e219c09291329a9737b46ac8d4b04e6353a6f4ce2b04fa39526c3cd8d04fa361a6a4cde91a92352c1358d4ea37f1c848df4e1b83be07949ba4e039c0609b470d4e119c224e246ac4d819b1a09ec6c04da99b5609ec6d44e09a15e35126f6d385271537a66f6827704e237a26f6ce0904da37b29c6ce2504f637b29c0c27d270138469c68e1104da37e29c6c27504f637a29c5ce2504ea38229c4cd4b04de35229c3c66309854e1613e82711c214e0e13c827d1a914e066ac82771bf14dfe0cd81d2a6fb07940f082ff02414dee0e380a6a6eb0b8407853738cca0b8c11f50afa6e642bc6da88b98d0e22e2857d0af1b7209a41359374a6ef4ddc13c82731bd14dde6f6826f1c114dce85782691b72371413c9374a15f09a49bb9373225a42bc9bcc6590d0e44da9b9d37904d2143c9b9537784d2019c035806d26ee4de6134937126eb4dd46d853778ba617743888540a6eb01048b553738e3a1aba9b8cdb504de37128b5c2dd25fd21ae435916aa47719a491d536f8cbe1ca414d86aa942322fc2a049ff93fe035c508536da05a42ca269c4ed09a54dae02280f0a6d304e401e80aaa6cf078c0f2821b00f20092047c26d011d4d966da82751b89))) (q (q (ReplayFast.packedGroup 6 0x15ac2ef545784da3d12a2ac2471955514ea2882d1089e351c1388db6a8a3514413b82711e855146740826b1cfd513ea27827304e23a22a27cf5b04fa3a029f3d3e7280551363dd930aa8970ddc2274ef58a862ea2779d2f9065611b43dd84ac9cdf39bc779827d1de950761239430a727309459780ff172a11b40918a6f010a4e4c122943f283a0d3c8ee8d47287239c2a0ecb9519260fa49f0539394de11b49c9834f079a4f946a38e711a8a113c03782b302414f962368069283a029a9c9cb95184a324c9f29392a893064ca218e10a88f3f0475182771f59500e30a8eff2806409aa22c2791e85510e1e8868f04c601c410451dd88da4774a0ec23728394f8e53793e31925510612383e91d3950fe0c48d7ca87b1b0465f543b80d206ba3fbc7f7117950e6184844ea7db11b422793ed02d6437aa1bcdb91dfa113ca1ac06f214550ce0359134a8630fac7ab542f891611b4256542d892a4be2a15cc35048e326aa14c8af23c9509e40b80ff10860bc2a12c07522fd508e0428087173d508674d826f1d7129fe53f86970121507e178842f0759507601f8390a837506c1fd83e51719506e53683e314ad0226042808914e1229e5268a97114e021474153839502312c5ac934b1951229e52683e515811bde9c18ca88d9f115c3cd46cd8e0a3dd439087270e2e3db47b58f6f0c8a19bc35986f7115a229c36684570d9d4b8e22992e2a8332c3472a8b46a82f10ec1a886d5a1ea409a368d17703d1188e36a86230da150563e18f74a8231844840527788da49dc1c8540f88124dfaa01c18b21e94eae28a85330a8648e2971c391089e088415582c69bdb17ac6f648a5914a05a497193251a694dce9ae906aa5634e3c6558c4d181a2d6c1f38453055a396442d8205a03603fc9d585bf04092296971940f114a4ac41a79403091a34d4238941126e62bbc6068d331a3a11540678e551bc6202c227883b05560a7616686bb0d8a0a746875413800a35a454b80d11751504645287c2a8072294a0181230679500e45292f90f8611c46d78aef189a343c9e1c45508fa4bee9e68da8a5634f0c1ec92b115de4b8c45293c31a6a11c4a0787c31b5e0f646f192faa787500c9e192b0a81b08d41c853c3a8064f0c577540387ce32aa9e1c46d25c6503c45287c3278636bc6dc92fb88aa343c97d91771b514f0e97188a50f864f0aa00c46d28014f0e9e18ca8a8030b943d08396a4f717bc9c548a5914a1024a0648a5914a0f6493d8315256332ac5778c0d08f6396482a9400a4f722941ec938f24f6500ca04527b914a4e3c1ec92e308da1cac9584efba72249ec77d540f8f1e34d2a06c8a5069e2bbc22a940d062a303468e8e55100e217424e849f08fe0ff45ad8bbf04ae3842a06caef08aa313423e849d10ba201c6d4815aa81705ac1c85409892e396422a8aa4a80f1b6c14e52b195de4ac422a9176914b32ac1f388a5093e500e42e88072805501622a8da8a8072bbca00cc0d1caa3472452c3e7114a3dd2958cd3515de1b7414e845525614e0e5de8247189522969718aef08aa0f9c24f885d100e36a415e87050e421c5c3938f6d1ede3dac35986d10cde4e0c45253ff8bde07b29fecde720b94fee5ba80ff15fd4d9623690e921464d9422753f980ce01bc0e844df856e113a0afc19909be16420adc5471a1d000e0af800302b54fde2e285d50a654fd61fe849ea7e7087c9d74211832a08429f8c793056a113a9d5c1dd203620fc9d58852a7df03fc5ad5199832246629dfc067015531269df8c48a75303bc9d453ed88da113c1c8823721bd43d608d90f4a7d7022434e8282a7d312141025169823a45a208cc5f508c6245c0f541138232044a9f3c23702d60e5a9f2cc2519262e5498493e387d24f7a9f0cefd26123d5a9efc2471ead245e4679034922720ec40546cf8e0a3dbc39087271eda3dac32286b30cde1bdc45688a70d9e17c46d4879b1226245c3a08898a79f0ff49e753dd9566091c54b53dba1d200243b853d98eaa0e4a9ebc07504c54f560b2816d00494f4e3aa8396a7a30ffc1f38a6ca79f0f9c5c653cda0aa12729e5c1930421407680e849ca79319a43aa53c787fa0ffc52b53c588fa11fc58c53c387ce3dd29e0c3ff14c94efe07f8b56a77b110c21b844923954eee22184370725044e0898024a773058c01253b78e8a3e929dac393072a4ece025823e92c725844b18640a7631b0c5f853af86a200929d6c5f10bda33ea9d5c2f1074e08029d4c5ff03f94e9e3ee8862a74b0adc186539d83f24e740fd51cba0ba472c22753a388fe11ec59453a1808e47ea9c7c47d271d4e7e46d849f19f621748108e08a73b011407a539b83f607e40228770a7334abc9cbd055093d4e56768930101a22b229c9c2471df54e4677c8f0104f609bc73893751df54e3e23d8c1ca71b061c100538b95ba36a467d5389a4ee0e629c2c44f20ba0ad4320538391561bda908c46d06e648429c0c6c11f354df6061812ca6f317fc29681faa6eb01ac12f53739bc6411a9b3c373089d4d961b982e4a6c71bc438646fd8d921bf29a9c86509354d36117902d04a54d2e07f818104014cce97c8c8691b7115c44988db11b210b4432849ca64320ec83552fb88fa11ec626904719554be669a92e399aa115c97c92e325f5479e02391e6a5f7115c24f909d093a0ff41f383ff189a) (ReplayFast.packedGroup 6 0xe1c3a983851b260b946d88651006e08c440d881f205622a49c9849f10ba201c871851b0da618943598dcf060242ec6da9371049d438e09190e30fd200f454b942114994e4e537939315914036806812ca7c717bc9f1527b847215f4091833f08da49ec3958daea7df11549ff527b84720e3c73893ed07b2127c42e880715de1fa622a927b0fd14fb653785ad19894f1e3009325070e1ec29c9c153198939768a885408c4706448cf438f871e08e43118ef3062a08e4a0a47e988aa4e2c0f58da902a629d2366c60120de0b843d84623871e0c5411c857d114a2e543118c9307d65052311c31519a22e543c7846d069e123482385cb000a1aec3d890850ea61a646e28e5d28fa1aa21c7c2390afa1e3c3ca846d057a0d6c091833f0e0a1b741c78e710d9a07849c9834f089e0b7c3f482d107263bcc7b686231da54e4e11c8123067e39c48ee872b1ee94776a0d83a517291b36738838f0afa048c11c833f0dba1c143c7879508da0af41ad9393278e36e47b686cd069e113c16f87e905a23b4c1c986239e8a00cc3288231103e22a4311851b0a3a35e47b346cd8afa048c11c8e71071e4e4c9e3878f08da1b345c68a5727f62bfc0c0945e8d9b048c11c833f1ce20e3c9c993c728c24dd4a3a8e82871f2efc2be812304720cfc73886cd23ba4f1c24786dd08da4fb4300932523ee1ec41c7872721fe3d147b5937527cd4fb611c8e710d9a47749e3849f10ba201c5418d1d15de4f962f7845527c7054c0f551dd891e2e54612947727c51b365df857d024608e419f8e7127ca4f1c21d86dd08da1b34300932523ee1ec41c7872721fe3d147b591dd27cf09bc7ab46cd824608e419f8e7127ca4f1c15e849f10ba201c81086cca7cb048c5ca8a6f184a51ac5974e6f972a29bc7378c92a7c308e466a5391832e4b62779d3c7172a10045374e71847235864528cd484730c8c1888bbf047210142be84a3065612ac9f08d612612097c9ad8075189a082473882dd27de4e42738c239080a3584984857d09564afc8448ef29ac308e4251946284730c4411c8bbe8f4b122c25642398f4a15f43c7846d024608e40f0848b1ac239c49f2834f2886113ca298f5705a2515c74153e5874a3a0c0428a829ce3476c9f2806908863bec0538237007e50026b0d42f04711fa6236844f05a20e421d2c3eb080229b211cc32b0f4a15f43c7846d024639c425283a5069e08e48ee8e5d21fe0b4416d844f0fd235846a24239869e11b409183cf28de4f9411c8db9286e3a0c16f81251da508e6a288239289d0e96a2a824504c24c7c984825f26ea1a1c03a83a49ce311b4256857d0f4a0cac21d848728c2422495f930926ea39c487f82dd1de73bcc98651218d161c0a3d2c57d08da048c3d2848b095a0cac5df912119560d3ca218e10a243313469993e722421a641f58f6aa7cf1e3c23681e120ba18bc3a993e6a243091c8909430a7c311b43a986e30f551e9619593e128f612946558bbf0f4a2d6a780d3f10e051e961a7857d0f1e11b40918c4d13b634cc07f86990f4a3974a1f94391e011e961a7946f0f4a065c0c6946d27d9397672e9120a8f74f84a3d547d8d060f3aa3dc46d24d632aa738c6871ce14f865ad839d177e313407f824707d64f82a3cc24727c150a674994291e75173e2e780dd018150b62318da88afb50b42be8cd4a8ef123c984825f00ea467aa39d0f5233d410e2319042838b05340e2457d8afa128ca3954758a9a0222a39c57d090e32ac1918bbf094a0fac7ba457d8afa4be2a38cf6507463dd22bec3110af951be1a783cc9cf306e473c5421810a35129caceff00de409a9b2c46d02da03a40fa517b814e3bec01f81f4a297078410682089df700f40534ef38b86171c2a04e718d5239762368e5c999b01a40d54c49901a22ea11cc23922951b7e01e80a88afb3bcc36f828b242645eca16846d024631246128b951df60d3c20483bd14de02149b28e911d0e35146a38e7b0afa113c6669345165e0c2407f8e70a6cb048c61291db165e231c07f87bf1e153bee1458b95184a0914091825f261201d41048b2f01fe35fca1f92111df53126145832b080a12ac130825f26121a1c03a82091e163e4c5df8699189140c6a108ea28dbf50b477986df080a101c5ca81230f7e378c6f38f6524223d5413790311f251b7ea378bbf1de650b40919463184a0cfc64982471b6e36d49088f430dbe3a0413d8f5b0e4e3d9236fc421184a324c1238db51b6e048ca388b2f01fe3bec033936521d21b7c9ca8cbea8e3324c99e8ccd0ec61db47b148c780ce048400588c6a8c712ac6f184ab06563d946f392111eaa09bc1368f9328c63a4aa37c32325f1397611c865b072538c67188e5d04f2381aa21c34f288607841a7846d0326068c9f290ab21fe0b442278d471b7a09f46e343a5874a299460e8e6f810a0fa474143a599564fbc73793e1074a3c22a36c1e51b6a373c09082ef1af951860919461183a2ca4536946b81fe02142008efd1d0651960339465014d518609183eb28c23d5c1238a65010a06047418f2d00d2423c9f254698d061daa969c4632086203c969546780ce02aca32c00b0241518e28786aea8c3507458c545f9e5a3bf4037908f286d517634b870ca8ab32ac091945514ca2c6404283e903023cb4741945b915e01a40535455a8aa3d5c1f48a82a8b3)) (q (ReplayFast.packedGroup 6 0x43ec3cc5263874a2e341f68a56875b4b041d64d998722366411f51db8cca1ba2865c79321951bfe37f87010c81068e31986e8833b068c0ce802482b7110c15b80f1008a5032093c2390246056c0938405080e0cda876c5fd1d0314b43d841af9d123a041378e7e824f08e40918127035e0cf4876872b20de11c411c9407118e3b8a876c123035e08e419e812708e2056c8768721278e06bc0ad80c307b2313457793710c4a3352876c4710a5e501c07b47e98a8e231a127c71f0f6106be0ad84ab035d092e6558bbf048e31320d7c15b0822104c09384710472048c297824f0fd206bca1092b1019e0ceca03824b0d761eac1c38ec31506054c0428bae835f1fa409184a30676501c0d788c7a1da2a940688bf0835f093c0918e6d015e4dd42738ed1118e476c03491e5001a00fc0208043035e3b0c7678ed50aea195c26c8ed70cfe019426b887721060eca463d3751da2048c4638ec101fe4b8c9fd47e9824603dca03833a8a5f1fa4886412786b6049c2329332824f08e40ad835b024614bc093833d27da1c1493182690f7e3b8c14582a305420a5c7b28f931d263d54339864b005208bc4128723113e3e6c34f82c5010e2972931c15b285e049e297823902b6048c2098411024e122c74f93830b864e5412f92632842033c06984ab06763d9495887290bfe3e4c13a8ba8a4c708e40ad84130822498a9c1ce9f03f6498ca1080cf256329340428a96a4c7048c255833b1d2615340574e9f89563b8a093c239024e30340698d0f20f622e2297c23902b60d6c09180c32562498c74f833d0e0a4e0c13487bf05160a8c15082971eca3e4c7498f550ce6192c016822f104a227c34f84e709f214bc7bf5383a8623a7e2e193830472056c09184110916505c9ca902704be12ac19d8e931eca50642ff8771008e3a7c7aa526386b6498c999543182b650be9c18420a84f3bec01e801301e1498e06192b103c2056c245942724c605b40b284ab1bce417436a54278472056c208812328360ceaa10ca5d010a2d92a0fca6d010a2e32a0dc2392833048c2a380f6a82f476ca0ac0691df54ac611c8127256233529f6c15b0472048c92741278472056c2098411189a303454182ad1a6a11840935373a6e6213a876c0cf21d94f065778a8302a634729dac73320ce1d529c1c15b0472048c209924f882a0cda826c5690bbd1b5630a904d0da9213e229849c82b7213c0ad506b848a0f3271ecd99249e0e420adc15b1c7a1eea093c12716b538f6395815a9b330e44334839482b708e40ad8e3d08de048c6cc92e10d7633546268c0d114a11f454183ff1cb2217441b906b01a6343ca03833ca11b1854a0b4e9588de05b41cb804703e91e7e87d879e9b334be40adc15b109f38f4300903d102b2a0c2d68d1c82b738f423787a516b6056c11c8e3d08de303462684ad1a6a1e946e78487278203fc15681dd0366048c3c48461195606046cc8efd1e5a01bc874908d03e9056e54181230472056c19d8e3d08de05a4985843b07220a640ec46f7872619949da415b9c7a056c9f08a830dee0cc471e846f0f4a08e42568aff163210ec24393b5165218a412383e904c23d5a37bc3311c7a11bc2568c4d01fe38f423787a51b9e3a54156815b27c22a0c21d848707264f0437b82211026205c40a8461106e210c42793ed058e4e0ca00c0c320f54fb606986c905954f86905843b26154e0e5d4938319354f069a58caaa707060412383e9283d056e11c8c4d0e7e303469a82ad22ca056a971c2471651049e07f8dcf040a2efc3f68085024d1bde5ac93830dee509a96bc2ad22c91ae635c844e9d3b17f436d87b09bdb03fc6f6424b88be033c1568e9d12260b320d3c1a728dd0926125824925ad42f63c48d349c7b38f45775047a07e1e6271ed3c108e21e3c823823902463134a0080cf1ac238f466a847d28260d3c85e94091b723b4c77e93e110ba43e42478837008a4b8a85eccd507fe2a0a71ecc4d01fa03fc9f6847d1c7a42f4a09c0cf27a2189271eca532832415471e5401847231345f08bf9114a115423e8a5d27ff127482a93e2a7e340fc24e53e19da63bf4874800921f14f0682392f8a06b40fc81a53938916409a9c5c6970e1d4b4e0a992d2a2cb11848b290fb0df9438e346876aa08f08e4871848b181a426c8238aeea6e31204655527b8c2a40ca84dc0fd2135438e74a8c4d16b62bbc07f90479a3a17bc8084e9f84da2efa102c20519553a7622f8e552715245e48b92ae9d2b08e46064e7192260b1a6ccc813102e10c44218d989b9f12145ad4db59816033c57648b995de033c606457d9d3a3a5413c8e9e871f513c7418f5704ea3daa127ca650b5a30ea11cc24f0afa0e3c11c87c323ed207e1ff88f4849f0c9c12747e9870e4c92369caef0c4b115424d885d100e07b42f78d1c871f15f411c846d049e0c3c1c78daf064e1f0a1c7d3e1049e0e3c203938f07b239c4577845522ee1fa21c7d3e1047239c41278327071e29341ff9414871f39c422a87e9100e217424f849d08fa4f02127c2390afa1e3c091838f0c4a093c35d86dd0dca0b74170833f2826411c2108123114a2e545648cd1197e1a640688ecf1db2158c28788b91cda09b4768462588da4c941c386cc849f0e3c1ec82390afa1e3c3ca846d057a0d6c93d82e705620c547388421073a411c2e58dc90f62) (ReplayFast.packedGroup 6 0x4b0410146d38cb61d5a208c41118aa0fbc649441187ba0f8c62e4403a0e60dba1bdc8d7101a47aa11cc00d002a029a0adc089190d049e02392068113048c11c812708221e3c2388089069e12340ad81df0c024c9422782b721260dec1ec8405070e3a74390437b84721044238815b024e0224246834f0f1e077c22782b7219641741bd907d04ae0c5c1e7840306361f0a201d32502ca4d24993860108e244349a38403134a207c7ba440382f20094341806905510dee0918239082211c40ad8601024e0224246834f0f1e077c22782b7212641bc99393250dee4d1c2018ef31e8a0d043898727110e0dec26fd3e71ed5100e992834f0c021bdc9a38471091a1e3c0ef844f056e424c0b290cb20ba4d2483793270f46221ca37840306f63d147ab826d282a3a0a201d46f069e0f3c47a8751004a1a0c034944f177d056e044823902461c5c0ad8405080e0d020adc717024e100c18b87c3082211c40938089069e048c11c878f091a056c77182391171100e09182390e2e0d0420181230472049c208878f08e202241a7848d02b612b426f85fd0dee1e8436981e30bba14cc89690d107211b4e1a7878f08e2123482e90cb089e221c17c83cf28de3664006800928621d9c87044df882211c40938089091a12b4201812304721e3c1a7815b0e2e231ca0c8d6911ea4174865844f110e0bec1e7946f1a663b7426f83950726012c07d44df8f421d4476d86830e0e3b62201c1230472049c208878f08e202241a7848d02b6100c18b907d046a22940cb818d134a268c36980251ad2137a201c1230472049c208878f08e202241a7848d02b61fa493584030bfa1bdc3d08411047202241a785fd0dee1d4c09186fe880702240918239024e10443c78471069e12340ad87e9092a06cc1ce82e706b6231ca0c8d69089e221c17d82f928de3b4476e8ec125f2017433c8e6d04aa09c420147e984721c5c091834082b71fa4078815b03ca50e23f4c047008a0e4238bc127011212341a7839d082211c43c7823902462514453840728361fa438282e71ad2113c8df87270e2e221c17c8edb1db23b747688ec10ce61acc02e88b10df1229e2a38239024e229c18f941906363bca4a2c239082211c4a0388c70246209a453c127063e3582413c0f71dc51e8e238852f09590226093820f01110dd665583538ec634a2044c08908220dd4837823906a61f0c45c8ee286a7151c1a9808927a210441ba906f024e08e499994188da72f840678ac886eb02241a984110da64f441ba872086f711c43c782e706b60dec9a387a1110e113c7a28f6d1eae0be417d86511dfa3dbc02e867904a220a4412822f007614ac7b347218f8614bc7ba4375a8460dd2369c0c306a602249e8872127461b4a390c08919a90dd60448353082211c43c781270472048c8ee837503be1804992842106821c4c3938f6b177e1c843d8837b268e221c9f38f448e271c8c970437586a602248ee82390246509c2108e6f1d064e8c45394132841022604483750472104483788b91d3d0dd6208808920de049c1a98239062e498c71e4089824e104424484710f1e08e409180890e26077c3009325070e0dd43d8844f056e4de4849471384721044238812301ee43b41a98089070e12ac9e08f24811308e42088089024e11c418b835324c61c4c30086f70f62048c29691031d062514a0f83530472048ca17908f1e5a06045414713882211c411c812321da03da044c12709121044238878f06a60c5c9318db9095a0c7c11c81230f461e846998f6d01124c941bd844f056e0bec8498f6f0e0e209c7b5408984720d4c60692631a661b14091942701123a0a1a9cd61195608e42088413024e0c5c1a993270e2638f645c8ed28e270fac5df46ffa81600240b5871323da07621a9cd6108224c9c23881270472048c209831706a607942228e3c86a7104c1a98e5d02d61b8601e81d886a7048c11c812708221e3c23893270912104c18b943906a6417407b85fd28523a043d886e10dfd3a0611c81232852104409387530dfd39760918411264e08e423880f70bfa3a040918239024e10443c78471264e1224209831728720d44221837b01e2004c87c80bb01ee39742a18611015606c40e8543989be38f2a1bc54109b2158a529c45305992516529808515fd1bde23886f70f6123d647a84011289366607d8d98a86311c40088751072a012c1c94e3da6d638f2a17c013001203d2a14c01f002203c2a05c5150a8621e483a415b82b603c40f2844e846b08d4a0553ed807a363a208c127041e104297cc1c719cb3664020839088234be42328411080a049c24693ec94e329c42d985ad19c929c653c85ab14e1104620892f8a6670c6c2104411a666104c2088a6d0b5a327a208d33308261044a1787bb16b62efc0918a8303020214a14542f863e049aa0cc12301ee231c769540d8cb61d5431a86a8a667503499994190f823dd49e8d42f27a2324aa17ccd507ca2a0aa0cd41928470c6c0935419a66650348ee94178f7e3dd2a06c12708ca4fee24493eda70612b272ece5d06194f1e3768f9aa7070c7c3dd53339ac24ccc093831f28994cce09384891ac14c0e1398ea29a171b246854ef5856e037c28b4a7588f6125a155c2ab061902260449423010a3bd2044ca5714ea150c044476f8d1e1dba971c2b726054ac623086c311a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3354228847f07de125c42e8861100e1f6c113829d1b5e343c6d48aef0e424b821bac0ff029f053c09442cba6fa41ba14ec089190e0fbc228849710ba211c41b8c0d04460b2c88692e10e7e1aec975422786da2d6c0638cd508fe03145df8089190e0fbc228849710ba408469a92971a39081623993a8818f0db45ad8d33018a0a7423483750b724b846d786bb1a1e031c188906f24d6347462680c3040a37b2063cdaf1a1e4b8435d83110112321c5df8a83010a2d6c4ea89d9189a373c07f8e2b025616f42db87ed0fde1fc480d884b1062080428f852102fe05f401a80c70f8e21a41fa86990b5a16cc1418227097d16e669a8375053a34cc0628089190e2efc22e869920461e321bac29d018a0dd40448469106a321c5df884318190dd66068d33018a2efc0448c87242a34d214ec36d16b602246438aef08b639bc14e8daf1a1e36a4068880b0fe604a407f831118990a760448c87053a30321b6c0c506da048c107833e86db0db469980c5177e0224643837523ee406469a8d0f08ba412a1bac48b06da02246438aef08b60dd46d78e9f1a1d0dd6577848b06da119c69980c5177e02246438d35095a17d41ec87e90d321d1c46988d70fb220343c391eb15064374935837486db0314091820f06750b2e57788b90112321c6068459281242bc42e8d0f106e211c2fe82cb0b720db2825c699204536ee94b8d18918f05cc4638f249b6b03fc71548c794de231c5264a6f82a2412a4a2c3dd27bd21165dd82231811210e1118f54902f4c5c2564813881a3dd214ec0c5102e0a740448223102611ac7aa8835a4f24bbc3d54813853a088c0448f5510264bbc9468db4902f0a740448aeb1812033c11188139dc61d647aa414f818641ba062c269053a053c06284950112321c5378d33093e2174810881323ee34d2409cc8708a24b143c6d0191a1d053e134829d018a12540448c8714de34cc228849f10ba4084606814f1a6a443439f92e10d761e320a7c6c3029d1e66228836e8f1b41bc99280c3029a4b6a3c5c0eb03ed1ae69a481128d1b115c3ce4623a1ea188c01244318d1a42fa124c74704531bbc7d24205890632aa0adc2ad08b210c20a7c7470f3103160ad86b919aa0a74191831725f64b8435d910d0e7e02241af8cab018a105c83780c3181a321c6268b5b128a1164156834503ba36ec92a40c599560d7c0448c0d190e27544ec8c4d16b62a0c4a28459055a0d140ee80ff269608144098817106a2114218884325ca0b241b7878b0f1a0bc406680c50452053c12452fb88ee4bea999c611286d4b061ef836e8d730a740ad86b919a9498e992934902e91ae6970910d08ee1e3c0ef848b0f4a41bc992840b1b0e0c5c19186b882b733541918d35062e0a74999835f195631340ad8345181a1e242308d330d860ab46f092c124c54cce14e846925f7121c20584aca5f320dc218836105914b06a009254a4c71bb47cd8d0b9a16343460586c51a61342e68586c12761342e6858c08912318540ef905d0bfe224428a90510da936be23a8daea40f0fc49cb91eaa3e311d422751ed82ae3c828dfc6670eb5461e22d84030ea544b607082e4a207007400b8120a0d710bc1a1906b05e10ebe1ef83aea1f31d2468d4d618e8a31d238bc4630e2d0a766b0829d061e2efa876c73d0ad20d62870c3db14e9436e28280a8a1a34cf43b650cb8e9a17b40aa92b8a137115424e4e6f95de34d40448c871e5a34726b0cc4d1cde02246b08cd515de321c5378455092e217440387531a39423e22a92faa097055456e4f2d8ea6233c94b4e9f81a236a440587f3213604a2740c3f122ee47aa737cbbf06460a72201c157080539760b981531e3138f601e80f294ff18a438148a786aa0f421bdc5f506f50a76606829d177d189623d8caa853b0a7418d86248f53054c63a46258f521f0c31247f58fea127a312cbbf15de229c3d480cf011232ac6438cd508f60f8431248a78112321c3d48123053a0c6c12b80cf05ce02247718f65114e3dd4537c3f319a926961f983f914dd229e15082970546103c7498f551f26229c01680571b023c9441581510fca29fa2dcc73f0b7125161f08caa8f530a7418b8bbe853b30345778089190e0a7462642c78d0a190214ec2ad019e0a746e782c70fde2d6c07f8128853b1ea414e808917a2251414e87a917922f8423e808917a22a94a04885d100e26923d4caef189a02243d48c869b3331741ff8a688f530a746b08cd5055a0b1c42e845f11e916e635d87a8858f033c40382c70b724cd26b0c47d19a9231e0a8815714f122c6972891321b50a7614e8c0c8e271ccc9a1876a853b0a741988bbe853b2bbc5df871311620a721afd37118990a76067846b09161e3c091815b06be105c255829d14ca054477188c71e490a76067846b055a0a721afc0cf0112048c1af90dd0eda32ac1a983e11ee522c620580cf0112048c643927b06bf2a0c0a883f911610a7622f8d33150605440f4880b10760a72163c45f03b6201c41b843103d20d7c16349a58ea62fe2389cd3515de02243898c86928b0fcc5f048f587e6126a463d04b26d522c67698f19114f01148c348a586aa41f240fc65f04811fa682c8c868f470fdc643437b86f641623a9c45b0bde055c0f547218d764ada38bd42d119e4b12389cc0d0e8e245a37fc04f23e11bde0c38609075e) (ReplayFast.packedGroup 6 0x13bc5085489a91a139c91c94889423371ca538067291a139c2ed85d10cbe2842a54c6810a81529ea4d804109ce04f4055548d89ce526ca4694a52951523627d94a1294e523471c54a9a94e52346aa54a789ea528a12ac82d04a9529609e8ea4a947371ca50c2190cbe0b1aa0ac7930f2212d4a0a53c98f221e3c9e4549f8f221a3c3b4523d809648f2871c79121c5526e14b949aa93b1dfc71f512b8c9213e48954cd18f221e3c1c28cd0a2bf1e443b4876b0aea0e748af549b889a0a6c6e3538989ce4e22629cc53191e0f8462b54998e4a39428afd15f21a9525e3928d66858f1e4c3c884b5058d525602382db292704c43b851db8e46476a226c7851b7910c63c985db089a17442e48e431c6a12d421854918f22523e3c78754a6ab013c9aa44bd8a3a12f28edc7930f1e0b748ed548d89ce48e2920c4f924814e2691c9388a917522c6aa84f11c69522e27484f71aad51a63c89468a91313bc27a8e34a713391c71c84ed1ab5191e32486471c7d291e2359388850f01ac0208287015528d60b8930b02ed274636089d0946728d452386c9146528d636286c31469521e23481f4a90b197c14d82dd0479520e1c187589ab319cc6ac5481835e09ec13a8f42a8ff03fca3b547d88fe181c7ac547b88c21b0c4e854778c0e179c6d5547587ce29d28a7c60f09163bfa25fc02f0c9e12fa093c385024d35be1358d6e888b01a401f914e887f111421f83cca88f511c138826b1d3551b614d93a0811f00b404753a185b64e82a35c57521a947be28791eea1ab19fc86a51ef854a47ba7abcf451eae09b4741500b807608c2641d3cd201521164228c8299fb2fec3648cfca8c71e94233833a916322c498853bfa77e15029f9c46527e612b2a30c46b0f554e263db87ac846711b41199388a25344a4101545f88ae1b0c964884ea8af11ac3da9406a8ab114447a54538d323daaa27c26104be18a4925544d847608f400486292269510e432849e8d9b11d436653e188264f826c4c0591b1137c60168df0a71b120c9c6436d881e0db29f6c13727d94b8e23487a48527196c1494117822e4b8a8e8c03723a14bf62fc92fca5b7116496d518180c64602832c4af20c927462f389d0a8431154a10543f88fa11ec60f543d8b6229f2a1cc45f03d950de23c844ea863181c582519b8436466aa14c5a7150d508e5658be323a63302a10d17703d90d460b18350a83f181c3028b54919f233c44953e981fe4fa2a0dc493089d38ae308858c89cb1734715407780ee1392a0cc013001203c2408c8110c3150563488640a0ff181c83f5413a85e07eaa05c5b10b5e29ca1e5c3cb0b15502622a8f58a80311c43d853f3887610cc1c953f18036003407a53e7828a05c29efc6010f610d462b48350a7b3066ca3753d1a116130c4018667072d4f06300906f016e424a9dcc65b0cbe0e4a9d8c5e90bca178c56853af8b3e169c5a250af88be42ba9d4c59f0b4e345a9c2c46f27e60e541c9821927a947fe7d4934e93e7086410d82a893cb27c44f291d313e52a160688a8486a30d448ff537d84ea4dc256bc5e70bd2179456b44df89be3d129b3c00b001204827dec46d27092b862f385e90bc62b82566c5af15993ebe02293b89f57201c8e94fa988aa114c22b8aa89c0b16c47024ea580da010405548119022080a702c59f1c093a6602093be9d2f0df49b3457d9d323a9474b826f04f615f2752ce9904fa09cc2be4e979d2e09d47d44e999d323a9413582770af93a967de826d1d493a667d78fab04e23a629bcc16b02c643d29b8c5b10b5e29529b5c47d217d4d2e2cf8cc38b4e330a98bc0ff12dd4bee2f385e516811b3e2f386cea5e711bc0ef92eba0ba4ebc22752ada07e127a514c5a70b5e28a292ac6350c521d5285ec219043e42f2527c5b10b4e293a8c3c73f217d43e62d38b4aa17f115c9f886ce81cf039c6f450bd8c7e18c49ec4e9f9c12115c82949f58c0e11fc6d545c18b4e27d22dfc85b0b7e17044294da78b5e369a67fc5e70bca178c67f4e6f8b4e2cea715c5d50a8138162d38a76918f044499f48b1802a00240bb4839a3a64154427482f891e387a409c47f16b51f3e06b86c511611e8e3e7836e84ff3d149398f6a83b7321c0ed8e2b04fd0d7e09d906e84ff2efc6998469018a291418e8c4d25ce343c3d18329181a36641118459055a1b1413f82c9221a4c9441c873f029a4ab213fcd0b0dda3eea0edcc87102639bc70d81db1c560ca418e835f1a662efc5778c0d189a32ac22d8223055a0f741a28247118e11ac41a869904fe20bc7028852918f42f469a86c325e5204e6438e2b10260fdc5df48139026231a73bc749230d386e30a848b1c3539be0628a449c5703141978a449bdb065c12d83d29b331d6493a81f49ac3088c7d84d3f878a221a668c6690ead26963778fa511af235c87c8c8491af1d1c6b048d3805e34fa45cc30907911c8688187210c812296668943d19a510462088b8d170a0f6c5ca483181d220360b381f48fe326946cc47e98e9a055c73b478d8082029a3c5c01b002a0482390cd49003e048237bc4830ded07be22d81ee8d734c940b086b9268107be2f781ee83b7076c0ee8a8a8b7303f49a0451f8bfe059c3c5436d831a229214ec45707b64a5c81f8b96844f41ec06192b0818f066403381d6818b02240628c87177e34cc1b68b5b018e)) (q (ReplayFast.packedGroup 6 0x36762f490108db71b6c9704d97880a12b26c8c4851b69358e07392ab1ac5093e127910c8dbb180423b92e1280e1b748494d8b87e61d1c22b887d2572236421593529aef1eec7cd4d718f6a1b749864d6da07e4d3a6b1c6eb25c1358623b81fc872b11941ca4d5b89da3a226abc7451a8135563e180c48def0d141f087630ded35361fb8d609a83115c9664ced88ba414c94b4cd1a0aa07aa1cac34f080a0e52513c34f080a121c1e649c79d2609b47b249b79efe15bc7924637a8a23d5a2e9c5d30c3d18be0698eda8967152c25944b78c161632259c4b3136d12d6245924c896733b4277863719a212d4259862f144e38e425b85af0b56271a676c4b30c6e12d47bb463789d218da668c4b509663e242748f7e992f183c5cfc5fb0c3d20462e181f88c37181c2418810897318342ef44b7896e12e430d861d0bbd18de31784b509ea3e02317c4e70c6e18bc25a8c97173e3e2264bcc9709da33446768e929a7740b49154ced8c5e18dc8f74cd189ce18dc3178b9e992f139c31b862f09663dfc5cfc7250d4d2e6e1a7846d25a1233e46791d2971710249ec4b01890a51fa4e7c5a7139d29fe3aa93b6948f143c914494d876e460a4a4c6290c661baa2c2c06b0b09022e092808a9283192c34f48df816a04948aa47f9839650ea3c9c4610d86179c3ce472da5264342340c043205d12f632784bc8cdb1a7434b8b008aef15dc798857b1f0d15de2bc85771e7119363268f1b0ada3c82326c5710ade3dea299c50d0cba22fa1d9c6b714fe1b9a0e1c1c317761a5c5cf41c38d321a7467640238bf2291a008c011009e19ac84b401f8ba2175c2c58d4d1ac6355c1d18577192d0066231905326c100461d981c3002200647238da51ab50066a4d865f2942355c28788cb027a36b47254011838619341d9801929361fe471a8e47095e193c32f8011246633446ce8e4d0ae621a400f911f1ca1007e33686810d061a1c7258e4f1c1e1acc3968217112d00461d98e2300221a0c3be8e4e80230ecc5c58e230cbe1934a4d87930f221e3c10c864100222534a4c89490d82150c4a04011a93608643c887930cbe190400891fb0046007c6a483b31c6a09c470785332286479c8cd8d8b1ae20c4c28e812511bd2e2e00c949b26de388c22084470d061a1c7278b8b1c1d1fe60e194a288631e3c39587f88387070c218466980d24dea218cb9b0a72374a0e1cd3b1736389c337864d0e0e35046aa90831ada193432283b3003208646cb827d0d3e2274450902b0fca070c71f8669282a10c443a8e0c8387191400c84bd003200bc500851b04fa070c433922d2482014c6d08d77292a36426d0d49b043219a49238da09b2f526c7108e2d10ce491c6cd4d6d8c9a2e6c69d8e271a8235548418781224a38826aac66f0e0e1acc32280192936227c456869f246e09f46c28e0a9a8335443c093c91abd34ee5cd8e270cde193438386b30c8a0064a4d8e13113e2274841902b115633446cb8d6d1aaa357c25e85731a7638ec6a04d97a93636168a292129adb3344841864d0c8a0064a4d8d8523c2383470b84bd0ae635b46cb8e3b85b6520a6c2c64d0cde1acc6c2821704ea015c129839d2106193432280191cbe33448718e431cce12bc25f87431131384e668864d0032397c3bf8d5f1cce48dc7098e169c4f0ecc6d28e270f0a388a713c3b301621dfc7264dad80821bc4a4d85db0ba24efa6d2d49b0c8d361629d8d849b4350546cb4b9b8766370a326c3b30c9a476c724464da94219348ed8e528c9b476c3bf93c91cc1191e28294a4897b00d425e455f8d06457a1d9d3c91c76527471d83b30c9a133400c949b1b12191c6d08b9b0a220104731877f0ce21e3c6d28867232e21a438290b51cd21eec8b3855f23ca36b26d0c56d0ade357c7318da48c8f431471d43b38c9a191c71c84cd0766144400c878f2792395c95187830ada1dd46318e271cb60e0c6d04647876613343c885d10bae1dfc3bc93c91abe399c13a90491c2d0ece9e4864d1b8e010400c949b0ce2191c3bf8e3f0766459c6d690c1218b1dfc86243b3803221dc84183b31b4a398c862c7851c59398ea4d813d1cc5430609e91e4a1771e3c845c72b0f753a6633884d29ccb016401581bd0121384e3c8868f077e1daa6d0ce391b4215cc43490b51cca1a3c86c8e129ccb1e443b4876b0aea0efc86a8e129cc701041c181cd047205d272fccd1218938ee3268dc697170f3c1388b8a9b471e4c180912094ef012c918464d8cbe526c8ed87290d521a0ca48864d1cc21dd47cc464d8cbe524474c91db29361ca485d86a90d06368c336935b09621acc53b8e3f1c1a390c326821722761cb495e4a778cbe1ca4a4d86a90d0619b49ad8e3b1cce385c53b913b246621fc716882d10eb09c443a4e3ba24a21a485a84d294ef174426685d70b1601ec3c78e671cd236942bb87bd0ade06fc53b84ab03b1368e00c949b1c76397c732802f0c9e44ec43b908321820ecc73192471b453a66845865f099a526c2ed85d10a1e232c09e8e990a81422e32f949b292e422c6af86a90d061dd46b1508b8cbe524200cc4e7291a00649c4908b29154e2627392390a664e22465c681119514cea4d85db0b92476c9d08532a713522400c948d2711284609e80ae8033529c03385d1003252343c985db0f22086450894891c8e197ca5486409423) (ReplayFast.packedGroup 6 0x372a163c0d311d2048c2198487091a447c0928de9067a086c007801704321c146ac8f431cfe0a9405487230e323d2c2738f4d058e3d3a6acc2c51ab137a606190c11bd224fa6acc21b001e005c10c8d59015243d41544d598e0a086c27386a50e463d747c5864b1ab21c647ca511f891e1234881848704323be41628f030e460cf287acd471a8a3a2c82e871d090e438e246833c8a7b14f4067891ca18705dc0e7453d81864c0483790c30a7a262c866c749139114f6061930103be0f6410d821f01a6008431f8219219a36cc87185ff21be07ec73f8433024a0f3477c819b0ad6145429e50e3930a1d344dc50df8436087c2ff91ab03f6071c867c433079943361b390c58e8a261a861c0c3260218c431f906f0eba18f410c8f51058a389c7cb48e9a19a23a27abc48708d24172474c9691eae033c06982690186048c10d821911d21024206834121861ca439194811f160b147a550c384d2048c0078017015607342ab8631001e18fc486906f0eba26e4265864c91d3034c1348123001e005c05388e9219e121c25390c3010a351c6a2905ca187030c850907b11e123a606780c311d2101486190c51211434624384a720b9433e1348422a19b09a4091800f002e086410d9451015643347a182730a1e3d2a866c269001e005c10c821b28a202ac13582790a1e3d6a7abc2690246086c00780170432137c7ab850f0155430e24a88e904d2048c0078017014e430a862c2690246005c237930122f6430e8618e9291d3030c10d821900f60214a288f5708124284474846f03f6034c2ff88f0a187086c10c81af0e4e0d02860c933019e23fa852c01d002e003c10e8def024603c410d82191da63b3c7688d69080e102482e80a708e239b4136894b12664e6447f50a191ce033c47443af868a0eba519c2572149282606980d11555281e3be87751fb5280e5198a03140e1b045044a2b811228aa84bc08913f5297e6088bff15564b4c52f508d802600240795039830e0f843b18483207141fe9af8202a0e30d3c96c50518be60344a1050499ee61de47b5503f88fa20e280ec47f203a4fa2816c111233d40a63e08f9aa0071794a3e4fe388d217ec9368fe303f140062b4819f0b1d3f8e8a78e45226d3f8630393e89f7b115c964849c9123122c4484faf89b238aa7c1c14d100e410a7a4c45527fd399e8bb93e29cc300b4136805726da094a726c09f01360092722c0b7008a12ca717d0271c5b10cc0fd4e19a72e4cd270bc5f90c1e11dc0fc926d2692442c77f80b7096507a60a883f1272e07a2003d043000e380a707c68b060225341304e018c9219bc383851d20e101260248531099637fe33387b0896712cc8144dfd89664e126fbc4b31f7937d625993789be712cc9754def89664bca6f5c4b31f5d371e25993d4833b12cc0ce46238966188a6e1c4b32331370625994728d7312cc35c46fb89661bea6cdc4b32805360e259908c9abf12cc8b44d51896643d2089c4b3022526c625991ca932312cc9de486b8966433a40ec4b31c89069625981a48ea312cc3a846d38966449a33dc4b321bd05e625981788c8312cc320402589660092323c67300ae09dc016864704a619ec1f680908cf7192c8ef87e28c8f015c3258277005a20a441588250fca08bc1fc80908abf1ca4353444d8f760312223c2990c8d10c64359250812b02546d943a384fa3622163c6451ab1007e00f84310899007e6f38dc70e4e007c15286ae812b36f41b38dd6803f371c6f38727086202543578d510e4e00443c8843908821e3c223828f058e357c369922f07221a0c34291f3079e522c00f42c78f06354204acdc71bce10c48d2828f04d2004433d82c71b8202546ff42c7802237ac6f7844b0882111c27b84f11be637dc29d85390cba26c41638d83061a37f41e78e0105de0e8c4b64095802237ac02b8def0bb617442e485d724b237cc32e881d1bea02542af8e00903b00446f58def0882111c4d882c7079e38041d189908cf7371c6f38431234a0a3c134802d1b36370433d89b11b86383c717881d1c31383e3be8dbc9b8738b470b8e67245a433443a49b18882111c8b083cd28d126be4d786c3136119ee6de802d0cf63934707881da4562074916467b805a01646f887e30fc2209485a922b0cf6385c2af8e669b8339846e34d9b9b3613c46e14d9b9b8e379c393912f09ee37026cac0111b3637bc6ff83691b29366e861836706d6366a6b7c4e91add02b614680ac886310c46f3408f84de015c0168d81011e01fc173812321413566177805d1ab13cc63a4822e9e370a8c8d24e698d061da2731c2a114211b7e09c86de9cc31e443c7865b0ea9397e3778e689cb718a43b44e57a5464a6c6334e53828a414421981f89ca311542f4907f03d9276e25980e32271273e29891bf0f6120060068800896712cc4e789da9c9f1154a3a410f821e4d02725c7c31b5d392639587c291a709dc4694e47880a4292721cf631f3e0bbc7844e3f829a07aa71dd03104da09ec7e349c7938e3d5271ccedd1e9e0b147ca4e359dae3d241628f829c4f1c8c3744e2382ea07f23bdc77b1c46400c3bb8fd89c471dcc3c08fe28ef73f84803877b200138867d38f930ee63e92709c47d09391f3e22f87ce9c1b11fc84d4e0b88ae4b126e9c5e908aa51f26dac5e71b5b115ca3e4da58e924b726d0cfab1119))) (q (q (ReplayFast.packedGroup 6 0xaa435283070e7e0e4420580950ae10e463a381df0c7218c431f821f0432123418b89a907e636f47a289b106d607c478c430783be1e3c23b857121c64172126c0830aae03341268307090e123c246839091d3003c00e80f123aa03d2205c21b043223a21c8c12308660e44318800f002e18fc00e87550eb6102c2af80a902d203c47698785054a3b622afc6390c62086c10c855f0551102e091821b0432102c474c2a90d4a0cf2205c01d0246003c01080a502e241bc2a180f48723048c8818631001e18fc10f8219003a0e443ab932501e23b3c7698ec11d860d942054307849a03340918631001e087431f801d060e03c46b58d6922e50c1e10d8083043e0f3c318863f291e077c318800f043a005c10f801d1bde113c23b90f6849b048c007801d019a3b7c0788dd70ae203d46ea824d08ee417474e90e2849b00740078083002e048c0668edf01e237f46eb85711ee20934183848d22063c1c20583f3262e24a2205c92501fe25aa183c24d003a003c00b8dfd1bae15c410c8f511ee2375410d821d043e0f34227817b03e23c841b289531306262c492847f109e42fc42d85b72315093600e800f002e37f46eb857104323d447b88dd50436087410f848f1c22113c0f88f2106ca260c1ff88ea8107155c318863f080e23c43ab88e90246003c00e839d019a102c207808301ea27cc246824d05ce086c7b0863d0c620a8c150831b060e3e3c74786e91f3a19cc6c0910f1f2d093610c8f510246003c00e80f1043a375c0ef821f089e07c4790803705ce086c7b080f504d218f43188f0700ba0a8c150831b049a3e3c74786e91052192c3398f972106209473088f71a7223e24f9c123126f151c19e48f9854614ac7c7912b1ef523c6091800f003a0e740668557080e103c04180f10042498a474c123001e00741ce80cd0aae101c205840f010603c407a873f11d211dc8868e9d0a8a1f0a474c557080e1d7e3af88c9a18a262a3afc7472199020e3af906f01051c9e4a9874712cd020e318863f0eae3b7c46488e90e4e020c1508e6c91d30864767800f00420dac0ba8ec2919323ac3a388f88ebf08647678631001e008431f816f1d8600dc393836b0eb63b7a393c21b1da20864767826905460a8476c8e6d0c9619cc02b934c8aaf155c4b4457183be3d5a2abc94f0ae20334091821b001e087c10c801d0ebe03c407a81df0bfe155c2438469236a0f3482e866928a236f22abc00f003a03d410d8017043e086419b8341091a43c41e787271e8a51442ab80aa8e4f0d04007801d01e203d42ff86310436005c10c88c928a209ac13c91950cd23d6c81e93250e4e43dc3c18fa49193086c10c84df0e4e3dd23afc21b04323b3c768826b1da515c606686390c62086c10c85711d9e3b443af826f04da3b648f78e6c8ebf03342b88d691ad623a41ec81230c7218c431f821f126a12344d8875f08d624ec1a0906f11fe3b8c70c87b30bd2250a3afc8e9126a123406685711ad60f643af8405214a24ea3afc0cd0ae224dc4a586310c7e1d5c3a38ede8ae3048c318800f0c7e086400e80f111e223240f8847708de15c449b87570ebe26be3958340927b1d1c7a845718246003c00e80f1119211bc23b81f10c6218fc10c893d1e2e1d5c7a8857113921d1c4c3493d8246003c00e80f111e2232423784770446260c4c583d9093e21748108e09130d2326091800f003a03c447880f50bfe077c31c86310436005c31f821f043207e44a78337091a26c46d98db704da351c0e688c891e3077c318821b001e087400b863f043e086449e48e9819a048c318821b001e087400b863f043e086400e82e711d203c40ef88f1127b121c234840d080a113c053878f1b6636dc6a3875704da375c49b8747129523c609182e7066d23a66b58d6921a20cda066c12311d225a406988f1019a43046f48469066d14f623e9040819b23c4091893d03fe440c4b480cf01a60334061800f002e14f477e812501fe3a0c4b98903135e437c054453d91e224f44b4840b0a7926be069854312e514f609181ff22060864150833d0e461cac29e8985824a3a4a49ec9310c2a40cc4b480cf01a6030c4e08985123923c64b480cf01a6033447480c3041e253c18b893111e241bc48e48f1938226ac23f891d13c217fc0fd846f131a33b44e5453d9df20b1478142c7879e18e431f8768819b25a41ec88e90436087410f8219073a034c067853d058e0f3c1e68e271b62033449e89af058a36cc47849af843a087c6e588f1889e155c478493d8432030c091800f002e02a48b08e35127a0b147458729223d24f610c8e7f0e5227cc49e8f4a819b08646d880cd019e030c091800f043a005c10f8d59089e43d485080a922c238d47a682c51cfe23dc04389ae91ef23dc36188f89e9b0f6431c821b04323d347ae8e8b223a20a4412922b1f2e48bc88fc9f31f1624f6279893ca14308746ac821f043236c4850844e9b6336c41628dc8a143033c069854311e126160078021214123c648688f108de11a44c283f1133d389e29e83d9058e389a850c5ff2075389e88f8e270e46033c061863d0c621bac374906f2142021c2a1890a9c4f033c31e8631043a087c6a38d45089e43d4713511f824618f4318800f002e02a439185430dd543d6238847708d6241485083f11211356631e863104321e3c6d986e9058a) (ReplayFast.packedGroup 6 0x169c4e544938c0e1f7c7f0440b88aa320a1b5c4511eb1093e48380cf12a906b623b8601049d05be22d8da8812b048c00e85f9012a11dc0b792990f66501c849416f82de23ec2d9854b136505be0d68495012a157c091816f06d61244366833c86d706b404a816f06d6157c24a84930d9a020a1b5c0950abe123404a9329131a272c0d68095265218fc23b816f0bf21ec435d932520de030c4e7855f08f21d242289329123618fc31c876b029a086c10c8f711ef63e8c7a88f61093607340e486570cfa21747478f3707564b6c73041ad835a1edc4d541ad812a11dc2fc8123003a47dc2a2909282df18c431f93290eb503ce48681ac812b23fc20588ef0f6e03cc2a8878f0c7218c4007851b012a11c448e80d111ce152c35384c71216267204ac00f004205bc1b5841d012a243c769436b8f1e087410c808308ea0b943d0891d01a2239c7678edf1d860dac4c148e7843a087c068908f1ad250da0f4c45503d1102e47787b701e6154410e821908164a4c041847505ca1b944e08931123a26ac23f908e881718e431f876b11ce102c47fc5451381102e28d86390c62003c2a586a7098e241420580d111fd239e31c8631001e152c2a286a7098e2704473890b121f034448e490b9daa13d476c48e7933a242c473908e920b3b847be8f9101a213d448548ff8ef23b62477c5f9253d03ce091800f003a1514079475d9fc203fc93245d38866087410c83250eba0b9409b85d291c7086c10c8f5f1e9e09bc7c648e19276247c47f8dd312851da60e5858e8ebb0c9409e894f0c72086c10c8105035d174e31c86310436086435481af129d156e23185e719060dac85f452589563d921e7c95f0b2e256a0b8c98d0042003c0bb891d0ebe18c431f875d23da272a0aac3cf0a4a0554318800f004218fc10c817127a5069e24781a682ab27841e7891d0ebe0552292c9e1079e247429289e107b20f3c48e8631001e008431f81710eaa174c4878a5e879f0f3c482891d11de102447383d908aa18c431f87550ed227242fa849b10ba201c81081eb029a174c4ad88cf202626e42ad88e08ed318c431f8755079e241448e88ef0812239c1ec84550bde126c42e880703d605342e989110ed2259c809855b11c5244648e83cf120a23bc1ec84091d3e239e23c933d11cd23be1ec875f08aa24444e488ef08f211fc99e892c92231154488898b0ea639dc403842b2489244622a88ef1e5a11e423f933d1249241648883cf120a247248dc3f307ce2602482c92708aa246c4c583f3092e217440389049237246c493c47908fe4cf4498491b8bea1d7c85f491193c2086c1e790bd08664f6499e88e7123a08641cbc5f508aa12741cb90be921b033c068895891034ab444045258a4a05560aa81188ba7087c10c91588b97172c2e949058ea6272247cc40714650e5e39f885d1f060e5a3b4c967215e26fa1e7c91d121a18fc31c876913c2274c482821b043e0f641f983cf11f22632482c5f5043a086448789691222201c8108e0326c221f406186bb120a2632488c45510ba4d3c49892930b4623ea487c5f508aa3864472890f10ba4d3c24d893108fa49f44bf490fa0424a144e5490d8c7e18e43b4891d08aa087c10c89e113a6266c48685f508f61d8c7279421003223bc42e873f0e8e201c4c69043029a0e642368969058a3d4a486c3e713352386471928511c1241623682e491f310cc85e48f788ae0fcc6b6887c8aaf155c4aa48f381ce1baa478c345219523be81a849a91db115473348eb90c6216430c48e788fe11ec49348c993263a7c4cc440b920e1d8c48843078bce42fa0aac155081623ca0aac155060e261a352c6011ac1025604a8981131e0fc447645718ae2259c4b2864d8d8225622c3c2690c7218c435445718ae2277436289be8ae31b2436189bc8aaf266436189968a4b1d1c862440b91d6055c473430782a2243a0d7d481035e3d6c1368f4a858f18e4318821b04323d547b2826f04da3e4c8f78e9283e33d547ba836503e1093648d86c3120107c61b3811882ab054c0aa8904835b2404069890c819b116c7404095812a0f7c1ed88ee812b23ac1f289828107048c0078017003a03342ab8083049a1cfc18380951bfa03c476982a50f023b6204ac98d060e09340418557019a048c0078021043200741ad82c7014a102c07880f5035a0254219817511d1025610c873f012a077c10d821f079e0f342af905d0b06161c0ef873f087207c4292864d0e8e27220d6c12304320334041824d08160c1c2ab82c70e7e06b22afc1df0f1e11dc82e41ad814a003c1ad802102ea007400780f50a2a03c42ff81df0436005c010863f043e36544748433079a06b430a945888173b3c1b38ed2858f048c00b80830436087c183800f01523844126855f0336102c24682c6881708640919103081615c407f892b125e1664496457192e225e42cc89748abf0c1c091800f002e02a410c8083049a086c10f8e11024643c4881840b0e9225d407f892c88173bf41b38ef8860f020c2ab81230436087c18383cd21e2121c205855e860f08642ab821b0106093413480cd073a0c1c7678ed11da639b432a8367005a08bc40d882320561f9488e88751dae3b848b0839189ce48b2183c1230aae020c126821904360aa439f800f002e00740788dfd0abe1a9418388c90432086c007801d01e2)) (q (ReplayFast.packedGroup 6 0xa5c53b40298062139c0158f730c8e3d4c06480291dc20b6c9a388dc819300ac3f0902b228e1e0479c8fa3028235e49a3901926a900a6014839080c700ac3358821050a29da01bcd7900e500c601591f300e500ae0188f9102b23dcc06480311f22018c7c381591ee608ac01b8e911e4600ac6ec8ddd0c9609ec1448f6300ae473c8e887e30fc205ec412902b03a208bc129835b073a10742558fa6851300c47c880371d2209ec0318f8702b23dcc79181bf09f645e414581d109fa2952115c6730cde3d8c7cf8079042b0a2c872415980621e147c840639e4600dc74880311f2213ec02c80631ee609f43e48e6480c700c47c88f23006e3a4403180c99ea6013c91d807280c70f6402c8671099a06fc27d802b1bb23774325827b01221f8c3f08fa7104a42d4255822f09aa459c1ad857723a23d8c14583bd083500de0188f911e46010c1158f530c960a241b28f870ce21e147b98fa7054212c4255887710f621fc3fd8825073620b426480371e72072c8b884211ec60e74137911c806f00dc10a813f00c606e42bc915d23020e7405984210836028c1ad823102b20af406481e701e23b82264c0311f221dfc3408fa2896300c47c886710086459c79c850b23f90d96018808b81163e42144c04300623e4427384ef1f0e01b409e889b015508ae0188f91104202c403940b5a1b23d8a045d18d00e71dfc7d1403180e63c2432e8f2301163a442c980430a1a0a9488388bf1f0e3e7c258805f0cee1324355813d1dc23d8c0558031016a085c0348f390aee04fc3e9408b80e63c8c01581bf051209a4151829b051e3dcc7a983651ec63c2402984c91dc2022c3f187e1104a40ac115822f045a0af43108f9904a24d5c72142899e12197439484c90a12232c8538ee11f3e3e1c278920c80e73c8c144800900de019c03980711e723a447c38f63036a00ac4718f53053647ec40f880509e2241486390d489ff46947d342899bb623cc7a984ff1f0e0a247b1804f1e462404748802b037e13c414d91fb103e46ec482c0571bb648b40468f730246483c1a644ff89fe48e2480c50d247123ce79188f322863d8a479c74102663a4401b81bf09e209b488c48e382663a44136802d00de01cc79c8e331f0d04ce0338133054a476246ec7811f451d0629d8f86871714e47cf438384d20e0c3a08fa3235249e41c583791ee6339413e8e908e8319bc32484af0e82189c10b8d851ec50e0e92392751f460e0c3c08f72919301ac0208346870309a46ed8ddf0f0a1dfc7d38f731f4602c47a9826f1ec60e04460c4ab11823c248d38f9f1efa139c7c3913f027a1cac43b92352106209415e88670ba63c8c1ad90d6918304cc17f872b067d22ce83b8d4b1ec6166c40d90b521a9226e15088218f0a3dca402c06f00e615da3e3c47727bd1d7e10582090b8638b23a7c02f09ee458a386c4f724b11c260088e308dfb181c92d428980220a22334c03f0cd11b5630990008abf157c70b4585890e391a148c2910b0919560e4923c8ca30a9452345d38cae402a102c43d040915660088dfa88b30044703444b88b24be2217c42b20d5109e0f086d4875311ac97e439988fa4dca1b0c4610df90d360089210868f004490b430580223a5a11ac41504690bd610f8d82840b112c4c840ef88ee416c37280ef040a491c93442e98bc62ed2161c5e30bce2eca15fc355031a43c2109c78f23e106ae84e885d204238244e54131843a379c6f1821f089e08642348465120625ac25381f0804326ac10d8f6508f210cc31c8631002e008431f821f0432115c0988491091a1dac7d387551f4a1d7c85e839907b2053424d885d100e410c48e816903563cec1d588c8826318c431f8a7f12e9041631e8639060a0254082813d1d19041604a8347020a030c8378095113608647a78fa10ba6084c13682bf058637446e684790261084e04a81351e0904c609888ff10a504c610c8f4f005a226c1368fa105d20b0c41f80950ba611e42178427093a217443088070fb6084c78282f5060604c44be89511dba0b141b08709103640ac6c04213812a084c1a3c13b1db9084e7d082191e9e0ba4061906f04250ba632886550ab23e5215fc2bf05d224cc18c8950842702d410c8f4f005a09b402e8fa10f2a18e410983611036208441183a911821f947c6870d011645bc46e891909ce1f1c9f2922f068e0d343a78f9c86c308b41178f9506c215663d08f9c875319cc02e881b104640ac3f2825322de0ea41d384e709e63e7c79a91611f09041604a8fa10ba608647a788ef086618f431889a7100a1e843758f9d11e63dbc082893b05463e342ac86971339041631c8269020a238a402c0951f42174c4778957043204ec71c42c3812a3e842e982191e9e23bc23c8433100a216c45982c3093a269c4ab870b0d8a0b144cf80e7121250e42f789a091e7087c10c83d906ce0e4c4c142c384323d3c47780950c7a18c4480895708be0b0c48488f31f29240604a835f11fd226e31e863904363d9444d8f5e91ff114c22a890091f7154c3e148ef91f6129431c88fb0c6223bc13486a908d61e3c10d821d043e086422784ab26ee371247dc46b0f1e087410f88fb1bc6113a47dc21b043223bc7b28f5504d6128c7ba48ef812a239e197894e8fbf025431e86311ac5025647287df01291e661ed83450f31025604a89d68fbf) (ReplayFast.packedGroup 6 0x3dcc3ff8fa6806f00ac7b180031f2200e47a982791ee60a4479191a71f3e00dc7c3867100023df44338869216a459c89f8f391e12072c778403980563d8c09e8286806f00ac7b190810aea1a44a08806b043600047be80031f22192414693ed231e45449098f09073a045c01b8f2310ce21cc3ea803900823d4c4288f7323263ce402d9064807301ac10d80ad004a066c1aa9318806f00fc2228025028a163a015c02b1ea600dc6c68f98806f00ac7a9804100063e440008f7d0532111c09e8a111f0e02ac01b9083097a3b8416d942f2832475c11d403780ca21dc8b6402b80063e4433980011efa09bc0158f87006e227c8c480391f321c1c1c5403980063e4413780391f461aec03187851ee63e9c3d084ab17462e4424f8457208d018e001889b1f2100e6001877f1f2100de0158f8700023df401d80031f2209bc3249083104a28046b9807f045e00e444e902b048a14e429d8f0900ba00da01cc35b057a146c0018f910ce600047be91890e0a1b143a48f9924ae3e8a018c63b0dd500ae0008f7d0076000c7c8826f0c9200ac1508f73006221dc43f8825105a08bc1f0911c8063000c7c8806522d900ae03280011efa000c7c8813d22da00ec137867310ee21fc42a8825105a228403f91b123120af41738705067500a688b8f9e8007000c3288e90800700047be84f700563dcc0148f6300023df400180311e4600e47a9865f053e1c5201cc0570cae09b42184031800600ac7b980291ec648cc7a982a3007200c43888f9880730a8c32d8714806309b40008f7d0cae015c0178fa30ada44943a7907710e606cc0dd82c50faa3ce4770822f028201148c2400380563dcc0148f6300ae00047be80031f3200c401c92330c62196c7a98fa304da15b4892874f20ee21a40dd82c520563ce47708e45006d00e67cf80031f321acc0008f7d0c9e00a47b1867900563dcc02b802f042e12bc6ec8ddd006248cc7a9826d00723e8c2b691250e9e41dc4348873037640ac44b87d504a2094c397822f05da056c42683ae807300ac7b98031054644c431a808a806300a47b180011efa000c7cc864f1e46494443490b500ae10c41368f5328da3b8401781bf10e61f9c046812500c63c22001c02b1ee600a47b1805700023df4017803104d209b47a9923313861c74a4282dd1e463b841ad83850ade06fc7d1857310de21cc3fe87e700060234067812314b6104c1a0403180563dcc0148f6300ae00047be80311ea648cc79184310ca63e8c1c29484806300a47b18f9f0cf200ac7b9805700023df40178ddb1bbe195c21882a30e3a3c8c0188ee124363c2429d913d026a3e1c7198f39039200e415e91f5216500e6037833b06820b9c18184a704a2113c415814710aa51aa018c71d05c2011490c813b0a5a0ceca498489274a03d2015c0291ec600047be802f005600c441587e5245900ae0158f5300023df427384ed1f0e1a149b7403180623e1c0148f6304e2015c01c8539006d00e63a0803180523d8c0008f7d005e00c443f87e7245900c601480b4805700a47b1827100ae00047be802f0cae00ac01887e30fc2420c41290b51a9608bc915835d06c600e4031c53b21b23e1a01ccfa30cb60af40008f7d236e146c6b990b5205600a47b18657042e12bc6ec8ddd1e1200dc0498f9905821afc29c8f870cfe46c486a889705d6159442b8730806f3d8c7cf8e43243d00c60148f6300023df4015802f245900ae00084f71ef900a614780011efa00a479186511d2200c47a991430e523c24029802b1ee6488c469402b8e5200c47a9802b0ca23a440148f2300fa00dc1498f3910de3e8c09f87fd02b900c601886511d22450ca368f09024a3b82018c02b0ca23a440008f7d00523c8c01c868722861ca4784805300c61f8c841882500623dcc05991b91ea502ce13b8d3c80c71ca4911808c8057194474880291e4606f40da8f7300fa3ce2014c0290d0e00047be80631d2213fc2818f870aee016403e93d71ee600ac3868fa30cb6022e39486a880c700a42ba850f234611142bb40298052018c748850f0521018e0008f7d00fa3ce401b886f10321ca41498fa309ee06ec2b685b50c2e3e9c25587c2806f00c43928fa6806300047be8293224a3e8a014d2290052140c7c3402b9bb6377c13b8f53009647ec40f82fd06ee4112014c0291d2201642738f7300023df4268887710fe420c3f391251be23e8c9238f528053086c035803f26a20b9c0148445028219a42738507004a048c0848f8701663c2402f87eb09a100a603593510d0e50cc246920507a2143c01f821b00d61a1ca198355004a110c9a8848d1bb6377c8d686d3021500060008e9100623e4401486ad1ec500a601580311f220004748850d00523e1c12280650cfe00dc2228f390aee04cc2998e431422073426b8f7310fe0e8412a403780623e4400082a51d2100c60008e910a1600c2014c0011d22164c0454001805600047c8865d009a142443c4001805600dc01884e7005614ac2948ee11f3200a47a9827b000206cc0dd80fb1e7100a601480631ec500a601884e7005619cc13a802901921f8c3f08825216a056427e852b0a523e1c7708f9922ce08b479c86551ea5056601b802a8193015c13a803109ce00ac0648f53005a02440d981bb1e7200dc07dc141009a14ac293903b01f50326014802b0cd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f603789a300ae008403e88e481170ff46ab407d864e0c544a1897b08fa02244c483ef19da271203cc06f012a1efa037c551004300844ef405b9bc23d546f2927f1f3500860108057812a2782010c09500ae1ef402d8057012a01bc4d58de71bc618e4318863f043e06ac0108df702e101ce31e86310dce3e6c360899f127e06ac187897280df025402b805b0c7a18c40ef847320321b9c03781ab00424ff2037d381133d016e02b8095067a016c03782e7001e087400b801d00e61b0c03c80211bce37ba03cc6310c7e1d5c3938fa480e718c431e86e91f3501be02b80950f79016e02b833d012a239402d815500dd016e02d806f92ae4aa4484405b923a4aa44b08dd300f1015e04a805708ce11a423284a9094e18c431e86e904323e6c361824d03e2254a02bc0950c7a18c402d806f00fa417400f80570dd224c42e885c911ca003c813854329264e6c0798d750d86193202bc323129e016c03e905d00de0c8c498801f012a086c02b808b00e61b042a189c0811718f43188d4280af12ac02b407d80de07844984079841e2482039c5591c2a09ac714406f812a18c431e806f06221ba418b805b11ca020c03c905d1bc6372425586c30aae01cc6dc40798c6218f418886e9062e379c6e584ab0d86155c6de807387d624ca037c1ff00b6239404a863d0c7218c431f872100de03fc6be8d7f20b901be31e86310436087410c8131095601bc4bd85e70c0e1864a3d888d111e254481087f3064624d431b807b025a030c17286bb0dce4d8480c890280df18f431885450dce25cc3608dcb1b924172031c54b003d016e31f86310c7a122c31c84890e421294472809500b60c8c374893100c64a344a8406381fe3c44361896880b718fc318863d091618e42448721090e1294472821b133624c44bf894f01fe091c78740578436003c0f0905d0ba2387422c8eff04da47946b3405588de05a4474930080a7088c7a8403987e6350201bc5e71f7900d678589851dc500ae27b8e88805345441e5400b8bfa1ec2001c3c70786113a000c0011efa000c7c884f500523a44005802b00023df40018f910a9600d43f187e1210640ac85a912b1d323e1c29c853b09b23e7c78491e11ec61e142d3859b1ee60a2c5db403580523a44005802b00063e440008f7d006a14ec26c84db1e12014c88492411e4606cc0dd91491e7100d601580010052000c288402f90223bfa014c00b0056000c7c880011efa04f42828f8711361e143bf8f731f463e9c25580b10e560d047a982bd118222ca005c0291f32002c01a8e90801700bc7b1826900063e446ed8ddf04fa09ec7b9800b1ea500d601580031f2200041c0402f80063e4413a826f1d2236347a94029805600040018f9100523d8c13a802e805300ac00080031f2200a47a9827b005f0e047484029805e09a40008f7d00063e443248ddb005243947cf866f0e0e1acc46483471d22011c77084bd0a3a21a44368871216a22ac45483bb0d960af41c18034805f000c4108f90805309a40018f9100023df46ed8ddf00260024038806b00f23c247488f8704fa3dcc8a9802f05b60b447708e0f005212f2017d153047608fc1b986290c56221c13082bb1299002e33282dd22d608f4005800906fa0dcc13288870c660aec4a6825e8057000c7c8882100723e1c03180011efa000c7c8864900b600ac748806f1f4600dc84180551f3212f477080730d3e22843f2889d2056015c5d0802f1402146c412807d1ea6352c11782bd0d920d6c09d828b19e6158c7b183a9011d01f60008f7d00b600ac748806f1f4600dc84180551f3212f4770807300ae0a5c5d0407380063e44134827d04f63dcc0938f5280ab01bc7d180031f2200047be802b1d2200bc01b90831402146c7d3871f00a901be0158e9100023df401b90832249018e0018f910cde0e2a02dc0031f221c1401c8f8700023df40158e91005e00dc8418a010a363e9c29c8f9f0e0e3e6402a80728073000c7c880011efa00ac74880391ec609d46c4403980063e440008f7d00563a4401c83a31ee501563d08d64807300e47cf828b00063e4433880011efa00ac748802f006e420c500851b104a0154391805b1dc2018c4a492250dda4924784906f1e72237c90682e7036a098c19c8f23002a002425584a31469018e0018f9100023df415e82dd1ea609ec6a5405b8e460a2c09d82e10ac625241a086ed285e44d420283a880ab000c7c880011efa00dc8418f990e0e1acc25e8ee100aa015e3958fa680ab000c7c8802b1d2200047be8037210644ac32484af174226b413d88991ea61d0c0938fa280730a2c0158e9100063e440008f7d005e00dc8418a010a3644ac4128ddb1bbe1a2c10a830104c2004c00483b1076e1c6401c8f99097a3b8409d82df01e900e60008f7d005e000c7c886491bb6377c35b916b0f4e3d4c7d1827b1e6100de0158e9100063e440008f7d10ee22b401b826904fa09d413d86990d2a3dcc7b18f53006a376c6ef9213243a0b9c18082d906fa3e7c97786f90d663e6201bc8290fc600ac74880011efa000c7c886491b121dfc3c28f871f463dcc7d3822b095600dc9208431036606ec7918f39070e45e420e8f63073a094a01bc05700aa3d8c8bc8f38806b134c7c3402b806e000c7c8802b1ec600047be91a727da3e7c77080351c023e643bf8fa30f0a) (ReplayFast.packedGroup 6 0x1aeca109043018605341198ba7047649a2099c133096212ce1ff8e9f1a2912c609984af88ae127442e9021258a4a2467c413388fa11ec5588c1b08e604ca1ddc3bb14f910e61238ec4877710e41dd4459988a1c5c6194361855a0d82225c0870259111e8078e0288730ebc6678551075e151421c44458e8a345a21cc3af0a960ebc51f9271018634b46848ceb0d82021c21c44418be21b042184439825a1fdc9c5443181fe04a43f687ef2036212c94393e8885317d48f54427a0421e2434690b70b76112a1e8d09d188d0f3e23e8c468797032477a43c799461db41a9c35300010eee57492d31a2d0ede22e89d0875f50f469443a79a4e022463e8d251802485418b8bb6874712ac7a243a1869e421a1cfd0191a110e763038b0128f62f1a1cdcb0b28f62d421cbc87d18250e4e3a292b280731d1c01c43919f82513c7d9438ba612097c03a91b28707471c22741338bf649b40fc8045091e04cc05b910a801f4c94007906e80df4d9481e930102d2171406e812700de10ec0a581308703037411f437d8c0235c21b9c8390d8a035c8e9842d1226294a1b2c48b0f1e18540b8815d204d037e06f812686c711f47ac435d8a8a4f1a077c30f01dd0d1e6d08d9e86070504406430188ea36bc26193870cce1eaa160c6670985093e160824e8513122c309828909690bf6827879885db1a0c14bc2c70d5101262958048852711dc14b842905261a92175c09b20de03ae06f80eb00490b1e32d86590f8d0b162718e2a8583169c4e642bb816e07449fc803d00490a7e0b48351260205040cc809703a104fe08a813e853311cc9534297809a47cc96787c6852714c43e342918c2612d4245906f264a0a260078efe82cb15a40cf8165235d0a1e0c6819702810a163af8277821a041c012420989220324104426f821a4cea024c4770c020124352804d1af2132c33187c684cb122c03791b4849f276412789cc84c3183412a40a989c602a212ac5f90f6e187a129c01f0bbd09462fc87b30c3d093e2a585ab136909363a383f30be2350211fc161026108f682c83f3255908ee34c808504420a0a117c5f10d823ef2116c745217d08ae3609360843f1194869421d8756398210dd099000108667ec8eb904e23f1a10acf671ed613ac7b441f78bf21ec20f8c0430a1a4682099c60f02663bfa0d5c6071699069630c8607033b169c5a64179a79a07b209fc6150a2a17fc0738179088210e477f813f03f105e60ef8e530bbd05c6234889082bb11dc9e0415b945631920acc43b20c105560978efa801f003c7224147801e39320a2c00f1fc5050600789da827f003c259413d801e37d209dc00f1bd504d60078dc68267003c0ce4131801e188a093c00f1b85044e0078dc08213003c35c4105801e1bea07dc00f1b3503e6007842681e7003c6af40e7801e3542064c00f022502d600781a48167003c3a840b1801e2072041c00f114501f6007817880f3003c3204025801e0092030c061224501ce0fa81f7086601be2e18efe80b703fc760401d88de039a00bc7ad0bfa1baa007c0c901e602d4058805b002e18f4318800f0dce3e6c2b88325128e01cc4a5400f843602d47b28de71bc603cc058805b002e03ec037905d08f204142a9800f0222124478589ab123a0bbc04183251269003e07d8017001e0c94470400f81f608647aa863d0c7218c4007863f003a1bac07c8f9b210a3b8c2f085f900f20b144b188ff28fa2482037c0b500b603ec10c8f5501e602c400b863d0c62003c00e843308ea387c37580f91f363b8c05982c50632256403e855300dd03ee23b87de81e702d4058805b002e18f4318832f065223bc4a3893312961ba494640c98a92005a05ac0b1002e239c064407d8bca02d447f807d28fa248441c88fc816b269c05a89088193016c47d8016816b255c3e7896e8167251c49f86c5126502c600b813d00b6086c10c8587035d02b6a238fc11f6609b475440959f2609bc7b2408f84d63f1a046cfd91f8209bc7d9408392a220e44b9407d88fa11fc491407992ae242406b899e80df18f431c86310c7e268c4b189bb12f640fc48a405b8aaa005a02bc46111261b2494840559c7640c47d682751f6d0086303901c802f00843958021002e0b1c198894e802f26ac03c8021002e0c9c163894e802f01bc02b84570bce01e4472808300fa0cdc046801708f612747de805b10b9005e10c8f550436003c00b893912aa088c4e3898100aa029a02dc6bb04363d9422b800f043225a402d83a7073e3cec7ba91e5138e253a046c21b001e005c10c801d123a03c47718dd32182033c49089c7079e124499e80a680fb23940418079043201bc02b8f5504363d940108705012a003c00e807d123a03c4771824f08f6156c0b8808f07b20e5a03ec021063623940418079043201bc02b8f5504363d946f38de11bc6115c2f387890e0a01f4046808f07b202b44b5898108fa0ab484e839f217102b6007821d002e087c10c801d08de37cc1c98479230d023e1348f7505420a8c7498f93005a19cc325822f104a227c2d78940811b254423e90bf0e8a256a03ec021063623940418079043201bc02b8f550bce01f4945849e80fb0f6c1b3936b12d901be03c80570f1201bc01088e5134601f44b08089010626244ca847b07b60d1472c885d011a250c18d897b1bc2056a046c2191085)) (q (ReplayFast.packedGroup 6 0x180483c80f9147e1edc18881431a510f465aa8c471a1203fc93385b70861050e06181430eba16c453143a7836a3c9a0a1c5b114a1006e00d8143248503e6003860100421e3c24591b5269203e21d0d33105c61f1a07cc615244203e21c0c3f102a21b42127c3ff272e4f920bcc4910abd0086010854b1a2e16ac675414f893e21843f9814e81df0b8477140219a5203bc2a38020812311540bc4021a87a333c0778a3f070200841e88091049e2ba46038e51202610b45aa424f9a122ba41e78839180d00861c08007147e00841078d09180e507c12785e508a63d62010c3a1074e2fbc59e802118650e9e2f2845916a90e86993927b19020f3c6238c0709aa329422888f51eb20ab41a285be8703001c51f8381074228fa1c0cd090bca0e045aa89f501fe0c5462343a1862a0e9a077c0ef07410e7e074802481df03bc2238007147e333c1cf8c0715d217a46e9901120262d5407e934108d90e7e1cf8e4b1a122ba4847824f085b4f2c236439f9c960e9a077cd2d000e1f0c9918a3f01de333c603842d1a1103be003839f01de12fc26ac5e30bca33e225fc007088e0e7c66787c325c212fc0b482e10d4912fe064824f283e3d642288c80873f0cf451f8447097e0e7c66785e516aa27d4264c0ff188d12fe0038381a64a059c1c0906e8043114c010445993ea51f407f8453178d111ea1e83a0885b114c2f280d30d8a111c6cf85bd0a42220c432883d0859111e229888d112a20dc432842d888a10b4427444581a61b1416641498e7205242b543d18bd2179456943a79a120f3c8478ae88743355451f40798dc61b5c03c4393868a0f8473b41ed87921cec3b740c989220ac42398227005e082406481270b9e409a017c18b02c200ba09fd3a7093904ce22d81ec800f34bc1c9813f063e001c2a28132873b18b48ce439b80860762099c13303ce28fc1cd80f70dda0e7468288cf18050e760f38091097a3b6a1cdc393062204fe00385450266001c1c9813f0f720cac0f38a3f01ee024477143958dde3bba09fcd2d147e04fc1c981330646118c684904b177104ce003854515d2001c09993290aa2152c6848c811a5a33ac22e869720450e4e0038133147e333c1ca85450736093c1c9439ba52611b48478d08872b333c099800707362ba4107824f26520e521cdc007147e333c1cd83cf211e151468443938bea423c1c9439b999e001c0998ae926520f3c1cac395217e17b468b4393a17e1d1467c40079a52001c22b85e70726507c1278f58872f0fcc24f4393841e0e4a1cacc810e9a345a1c9cd29000e0f4442e9021088a1b3a113c4731061060e2348182830b43ec4684183a066111c9a0413f980e342498d8c4682334b8c20b833a80b303ac83d404f81ba171409881270295001e0278ccf063e28fc0038311074d001e1888059026606cc51f820f000e181c5a88b0b25522a22003c5e70736186409f888d08c64cdc40390210f36169c43e895d20861cfc5e7814d072a2f54241861b03060614003947680b30c44107813300b2475ca0f811880b30c441078133062e122402c86070f764c2c08c405996a2016457e41718476116209fcae728f62a8a08cc5e70c32223481081190f2634b208ccbf7252e2f3a027c04f0a8e046206fc6150a3e17fc09f919f01be38ba08cc04f0266333c0b88a3f0726022462180c51a4a31f43a3822702323002113d2a9055a089c5724119947e022463e8747169e310c07f848520322b9482c8119119a053480d820102f60e5c20681d2872f310c65183e1064612aca3c8bb6872728fc1cb8393073a2c5c58582ad25521e4c54488d520f620ec06188d0872f169c68a439388ce06cc51f901909924ebc1c9840d0bce181c5808619111a40841d083968727179c3038b010b4e18644bb8c1b111a120c30d8807204251dc0c2818320b2001a16cc27d260505c62458133147e1eec9858de702e22ba416c8c072552245c3a38c7e85b3122c07d8027001a185477f902724f606cc2338323095a4c243fc85251d26150c29d86af1f123e4c13a925e80a70b4416c844e809f013c66784bf00a628fc1c98d0880a728fc23493a9011231f446b86ef06620cac5db8d9900a6300225fc4bf147e0cac07b809109a71cac77144bf826611a49d483c7268240cc19584478b864e6a1c9cb5515d2311c06880ff088d024604880d301a22a8a048cbef019e2b4a027cd2d147e333c0278393089a2d54580809106462dca1c9c393073a310c681931b18010e4e58b8b3d26362c2a02ccb4f167a2d142f380588123179c5808c331872016634c86c10725013e09981b309161eec30a927b01f6158c81393951dfe1db401384e7013e14fc29d80011d263e847c4867509aa016443b887f21061f9c048826928c60cec984909f138e0b740278f9b1efe26dc25f44cb82d2074a264cab116022a2225ec6c10d862fba259c16701d2521a1ccc6c5073104ce697813314f912c60688446895f17b4346446d88f632921ddc791215104ce1dd8133049e0ffc74f8d16849f11fc5aa4133841e04cc2a283ae800f093c0034459849e189a11dc24f0fa108ce12787ca82670ebc2a883bb092a0ebc19e8233026608ec25984af047711fc23e8b16846728fc1198d0527863112119c5f5147e125422c8717213a481c23e885d10c231b485f8fbd07fe201c419846d0e7e) (ReplayFast.packedGroup 6 0x69444787f3025601ec0eb81d9033605dc1bb86330c6d06ae224854d09b2132410d8467095612940d5819b26fe075c7d7863928de00fc04d85d50ad219ec06081768357086c26490dd0892153430b87bb0a8609e40bd85652762169c0d546578b62195a31ec63322fe489c87290ef249518e630885910b1a13fc1e2868f0bb23c02174c2e90c7106ae0d5863c8caf169c527849314c119565498b79250a2dc226ec4dd0d061642301c62d20cd0b0ea1882c30c3222348108603263a2de42498b028c072db42498af687db0fb41fc8b7c8893193410d84490c06194ea3390dd015d180e30b821b0656158c32686af0956119c3dd865321fe195c9b8452796de124c57c44498c2e086c19585630a2a184425284ab0c9a119c29380af0f761b9482d8653089202ac6c7860300da4cbc88890ef0eb62e2c88985908a4f086c30886170656158c28a864d0d5e12ac00f86550f76416c2fe86530ba243fc2248527205e138c2798ba488931b94076844902d649da32bc6e50c22075c0ec860302d6112232ac61704360cac2b1864d0d5e12ac3dd865321fe4dc2329c5fd0dca0b6c9d5464f8cda124c34b8b768c9b0c8c10d45178ece0f4a26fc5670ed509e626c85911f5e444c272419f8c223bfc0cf80e684d7137c1358273288909ae7a5826b1eb5023e16882db1d4a48e402093f70a2e0e7c715408d811a023c13982791f590b6631f821984320b6475482751f81023e0478fb68c9302bc2928f9326fa3a4a0e0d1011cea07047414647896a086a320c629239118fe16186388c7b2c5430d8c188c772b5c31ccb0509262dea31ad08921ce1642319d08926124afc12f931f284916a63c5936702e915c62d485708baf175c876844e818300941b580c08b7f0e3c87f921300220b44001859481533ebc0548e2a8343068433d80028b5316a452c41ab83561864445901b1fc22d32267c34502a24b0202fc05f1f25086e26d821b0a65069e20481a68437086c2df85a7099d18c623d8b2a8c57169c58a45bf841e16fc313c5a70b5e150c67446238d0a16422dfc21b0b4e16fa310c5af19c513ae2d38ae289a317a42f18ac6899f2b8c6e98b4c80bf13ac7c4405189a24364267805f1eca19dc78580511f41180e0c78199073e19ec89644f98ace01e2279c4f309f213ac6ad44f99f0213e474344f39eee3de42798e84889303b428a84750dca416c2fe907527561304172875b08921cd22e8c1e32099173e021804d03a116fe6808ae319964f0c62045bb98d22b3c0ab8ce88b27185c2b145278a4e03840124587a032158a2b9c6071b5515c65b88afb16022eca2b2c199031e15922b6c6d7247e1f1a2b2c36b20dd157e2d38a2e8ab717149014559a04228945258e091479155e2d38a208a67169c51e45278a4e0092298c7670eca352216cc2d9043114be008944a81d30374074452b8b8a15a471145298ace163a293c67b0a2d03a607480b48a1b171c0604509807e1a92283c0790f8d14162d38d0089ff139471544fd81ba0e7a223c45121c10f7e44a886528a90e7e0cc83de86d703741cf421b89924064113836b043640f40b48351260217142e180dd004a06642c6806d03a10dae2f184468437086c26d847f0c0e169c1b58c7a89b7169c66544d580da436a10dc21b099316c42d38a7a897f044c21d931888db169c59644598bc6179459d421ba032086c5988b43169a17940d2888d112a211c81088651c122d849929327029a2c9c1f984511b49111e2f28d00885b066495a43df831e00921e3c025028e4caa1d0c3df11e1086e1138143a67a10ec99f8195022a04c411f931881f3008400387b7275234a2049c007004211ac51f860101f2024c10d926b02860c7ca2b8d710aa20f1c5aa8c07188e1bf46844143800e086c88680210c024c34049903d01f228fc0a183a10a8a495a1d0c007043647da0a1d10d0c024c3481e814305274c8c92b41438c0241e40618142843728fc003802108d6024c300903d20f21edc3da821b0526121c2068459062e4d241d0932502c2030c30081df0f1e111c0758025017202ec1dd856b0bbe180c2168c7d176e418c6004447832e4b646f6825b08860d5c864830d00ce18dc5dc442d89aa186444787f3025a01ec216863721fe097414b442d8b4e2eb2175c3571cd10a4e10d800700421ed43db8601012641e4061903d01f211ac51f8447091210b4300903d20f2030c3db844726920e8425587b51a5a4c940b0860120f203ac2358317207a077c3c7846d2686361c4438bb90d3218dc0e382eb00da0a4c9178f8109be3d6c7a58f791ade3cca236c52d0f8d10b6992860103be1e3c1e8d39d0172113c018cd8706161f1c31680308437001c010860120f21edc06180f9147e050e18884468127001c30081df004211ac83c932501261ed436e930d221a02e436c8143090e0eec89884ac8287001c3008021012635c43da80f928ae4c340ae831f147e1c743b6821b09922d52049c3d1028611b4010800708d6205c297841f06761804986910d0cc241e40ef878f264605749ce8093017249821e8c00700421804236930d0d7641e406180f9147e10b4062831716aa311c242854507a110b618b842c88db008400387b7075d0e8e1fb82230745116601080070f6e180483c80c301f228fc223cd29085b2d543ae8c468287001c8fb80070042))) (q (q (ReplayFast.packedGroup 6 0xadc9ce45938ea60fbc8bb458b81ae39c48e9453f8a7e2a0a2b8c60d173d14fe2a58a730b5629ea297c4750dc6196c3d842ab8de20aaa295c4651b2d149e1238f428a4b114ca3e4517880e51ba287c47d04cd143615b84ce8a132f7410d8c1e89cf114c2288bd289cb43ac453817489bf114c22a8a9e89bb114c80144d982e63b0a26bc2570551133e24690d2820b1f6c95b40b38f1e18440c487350bbe02cc08284e109c9132e3629282895b1b2469b44498b4e2ffa20fcee301a62a121f6cb6111262c421ebc6c10d8a2c3a1e4c32f0d5d0f0e5478b110f9e2d7a1e0ca0913de035c50543b388a6115c5f940c18cf60302181c00d060508fe0b3823e874f116c267438988020fb21bcc3890a5d0dde20984ca86cb386c1b2421f890e087a1a6c47f0c610c2601393a885d3123447c42d988fe41fa169c47d08fe2c4a168cf491a010b0e23e847f16350ad623e8c36816711c405987ac843b11f410e42678d8200da121cc3711b62f2a120c5b114cd08e6362938a843b1b2401b421b88fa213a0d5c6c50e1506a605a8efe82db114c5cb41658c2605940b680e301b209dc05a820a82db184c0b2816d050a02d413b804a82db11bc0b681f48343009c19e419f981e1b04608404ba04e10f42868e2e808f090c02580470d4900f601e85088313184494741558d0a162a013c0270a6502a62438d96811f0b1c353407f8cfa0872013c21b0622009a028c3a71e79009e0288543004d014601385150c22193410d807f0ca601448d392130a810146054821b0c9a01fc3298051004e406486e832b0d5e06ac6d78155011a0b74047415595c206944469021160a124c32a40a9843619340138051035636bc19586af08263e4c377877f1f4901fe10d81ab004e193402890191b5e2b8486e832b08ce01fc054926b0c6502a635782d880ff4374357840d1f263a4c319852504ea193c29340518356009c6d7805100fe2b8432b407f8436122c0d58467096a12b410d832b0c9a1abc0d58649268a4c22028d019004d010626f8590804f086c19181ab08ce0104013865300ce014486e8a3b0242079428780a924d64c240d44051804e194410d8041004e019c19180a726ce122c0d584670f1a12b49a2841f06b605541958f931eaa192c0284027804e086c03f8041228643749b381ab033d01fe10d802721ba01040d5832308ce0ba403f840d26123e4c74982751ec901fe9b382190e124c240388189242622e40d08590804f010410d81ab00fe450c0139367033d08de26e86a8833f0c8c6f18e931eca0ba413889c71eea0b4440f84a30609009e10d832b064601fc35784d909ce01048a181ab08ce0af42459345033e12b420f802706b608dc7b28f89138e47e47aa407f8082086c0d5832308ce01fc6f1823880ff010410d81ab06560c8c23382bd09164d140cf84ad2612009c20f8237035e164c7c985251eaa139c26c807f23ea3e2211ccde71d263e4c174827504fa3d947ba930906122532020c21b008206ac308832b0646119c30b93330baa171c11c86af09b2143c715858b04ce453434187ad0d5218b432f876b1c6e0f04056863e8473086c19580410c2e4ccc28c85d5048208e42b1809f04f30e7c7d742398482086c19580410c2e4ccc2ea81ab0c220c8c23380af04721364715858b096a333424383c10959090610d832b0082185c99985db0bba17540d5832308ce191c174803505b60b4c30880550c6625341e485be846319fc26b40418a7e0102054c40d0826128c0e582308083086c05490dd06560c8c87787150482010416d908d21ca09e2120c21b06460cac8778715222202a486e81ab08ce12cc93591f70eaa18cc9f0824104f108c62eb8fae8153086c195832321de1c54054804105b6423487282308083086c191832b21de1c54020848b090e128c319821b064606ac0d4cf751f263d9413982e88083086c19590ef064606ac23381a9095a378c7858ee3069a090409280411d2506a610d8323065643bc38a91110352119c172886b043608c625a82788153086c191832b21de1c5430881a903564e4c118848723ee18cc1d980a905b609e2054c21b064618449c9846703ea0b9402580a9048108c610d86112726077c191832b21de1c5488881a90356119c11882db05c24b8413c86331b4625341e4821f0eae1dea13cc21b064606ac7aa809505d108c6308939303be0c8c19590ef0e2a119c11892e105ca004422782b504f218cc90983c5078618f215aca77290d09e60ef8011089e44448778279069e0de445b877a84f3090402082190ae108c619591f7076506a621e81a905a60acc22181ab04360cac23384ad1dc6164c78581251d2607340e59319028d06a616882d505a60ad410d832b064606ac89081a906b643bc38187150d1216147cd80510c8a3e4a028c2bd0aea3b8c7aa85930066139c26c82311f12206c85a80508153086c19181ab20f24d947718f0b0b8a0494749945b015106a616882d5056a086c19583230356119c87787030e2a138434482790c8e06a47aa80950c7506a6168843d0886086c191846706ee0f5c0d4917b035e0b0a1bbc61105a6086c23385910b1622bc2954279a6861eaa12ec25d0a2d06ae10d83110436132486e81ab0f164d9c07e84490a86153432684670c2e12ac25290bb018e4d6485190e9089e1eec174906f2762) (ReplayFast.packedGroup 6 0x2f4a138c06f04c716c4535423b80de076e55f85e9202a2f4a037c23b00de13241318495004e076c0104263892a0cf423e93270a8e282c51b883913dd08ee184806f099208ec99393b109d640549e18bf484bf16bc2d38ce8849f167c010423b892a24da10bc5e90bc62b8a037c06f1496115c24a847d093a156442e406f8992085c23e8495049a0c1c39f806f249e08ea126d03d0b8640cc8eb9301092a185c037942f0f7e0cdc20a823b276a4954000909128e232c210bc30908fa085c2f38fa9093a2174403822d17fe4abc571421788fa3ea424e885d100e085a11dd20b1d2a0bd2119c5e91796404c6ce85b9287d085e57a8c112672292a0edc597147906d62348d98831b11fc2c9417f8f3e0b220bec7bb03b505c694b874d02ae0dc2065c187075a4e3204ac18d114d02362fa945e80c31524030808d065e2efa046cc8700c2023418c8bbe811b01442aa828500c20234192809507e2335204ac0511a1602545f88d0d197e0ecc61a82b50cd60ab4213885c812b0144685817f1a6901860b8806106523032030cc8702e201841898c0c80c309a42aa8285012a06cc02887c10672018411082dd019622940da882f08320e440be942a819709a4142809500a21f040658fdc80c315541348285012a014403088a51a1e05f6228866b10ba4084028817d1a6906d64528d3510260934687406184d20a1404a80510f82032c7ee80cb04d20a140d980510c820182065c269019505fe22e85f10f3a2364432866b19a905f63608dba82e3155402882bd0dda342c0b8831d02fa321c02882bd1a161bb411187bb1f7505f613491e324de076c93984ab026d05c602882bd1a161bb413482850f8206cc04a8fdd083205c47dd8223190d05c6134927524e6478c7958ffd1d7606d413a8f41077a3f220a5c435029504de0b8813704e609f475041379f8a09c475b408d826e02320b8cfd31d4e09d47df413b9e2606ec73a4137977a2ea43608bba81df01342634095812a19dc5ca40d5961a19b459040cb850a06cc211409587ea0fec62e408d977a2e545c28ba916ea11f422b83f10c9d018635d87c500c21fc48e08fb31fb2023413d826300d63aa2030cbbd172a2e1429e8b7480a3152413f831300c2386c2158095027606cc779827f00c24aac06a8421019609dc7e0861321124c7c12f937500ea16540048ea927ce014206ac061027603369a28276819706cc77980cd0196091c9ee8b95049e2eba066cc25156630ec9c788ec8197324c9c780ca80c309fc194813b0366018404a91dd084210ac7ba40cb958223b464f4095864a09fa030c27f06260ca409d81b3085605c4066834f04fe0c94779841d15de0acc030843d1bc609fc3c782df05aa3b8c7cd851d1efe153c18040619eea378c066827f069e04ec23a878f042643cc4a683b900023cec0bf817d06b611d403087ab070e0e1479282e5036a04dc74940619eca085c15e82dd01de3d5406a80cb046608ec414882300c2174c04a89c7220e3dfa215c5550f8510765978a8b168e204c47643af8ee60002159ccbf05a619ba13bc1b3075d0336066832904fd0336066831304fd0336066827702e2324c62e82b3159109de066827702e204ec62a83e50b4509de09d83f102e203340d9841d04ed033666a864702e204ec0d987f1019a4d1458c8a8b08562d1a066c13b03661fc42d180cd0cfd168e55d8c75182a10ae23e88ec819b04ec0d987f10b4617cc066842b08fa39dc61d45a38276168c5724647827606cc3f8817108fe191c3378ad48c8f11fc3238add0cae31d2323c47f11da2bba13bc1b302e619f478c87a91575082e21e8443081e0f3209dc27f0c8e0ca466a410d824e17142e18eff041610ec08682770276052a323c549092a191a0b8d2ab04fd02860e780a119c9040e21a90ce8203040c08081708d0316ac65b467f99f6166c681467d82e629bc78c467b82e63c6233bc3f1170909fe2aa827f1a6519d620086991fa51616202834f27721aa49ad86830b0919c605090368cc7117c983427f981a198c40a827f264e19c2331c31d0cc519ce3a481570ea641cc982427f8cea198c339827e8ceb0cbc331427f977e321c11183f70d3209fa338caef189a1f3c33846738956076a331c66319a90ebe2d183ae8cc7198c338c5491a1d19be4768cfa8cdb088c57f466b972e31321a9c76d06a632aa333c415039d0aae155870a8bb7114c2ed4663892a146c14281b30a9e29c2023c4770c024ba402346578be6033232ac0a303ad191e2aa82848807088c5c64107820e028432281ce850b100c68740c181ca09dc1428191018118f63e1863c812317cc048459388aa164a201c64719a907be22d81ef0e92100a041d14d01063f2a326c4152011191e323864d062634d422b8d33258a2364432909d1899194e57f83e31651193e2f892ca8c9b191c68586ed2051192e06193008c8f34cc32387c3064a2efc324c6991f26153c35746479a6614fc32383731819191e5778c0d0c0241bc992903d0d8a030c0a68c8725be3472322c16302d6009231fc601207a18f6970925722190ace1c98cc482170acc085451387ce42ba11ac23500490abe28986f30d7a0abc35a463b97c2035c56446398af61e1a318c60b04a915c63db85708bbb1b24449932111a9176e972935d02d906a630981a88baf0f8c24b45bf886e)) (q (ReplayFast.packedGroup 6 0x125413d83fd034900d626480ad08260a1c2ab8285099202b4209840903620a1c0b584831b4e4c9c2a184d101ee00d407e8572806b26bc01a4287850a374c26481b1264e13aa142c4c903624c9c056841307b2083c12181a483631324056840908260f6410781b102d240f48eb81d10bc205ec12782850c3605aa142c60705b2115c2298270849f39bc87c846d049a236c2e041b183621324056841307b2136c570860711d647fa0d8c4c9015a104c1ec820f04ca0696a14846d049a38642e041918b4e2ed20c3c5a7194105ae2d38c9082c7061c16c40ad841e132430b81d703b2058c0b58285015a0a1c3c78471047606c40cc81a5226a18a434393b321fd02b614284c903b205ac0eb8e931eea02b4127827d03210a1610784c903b205a4142424f891a066c295824e850f4e0c3df4285a862169c4fe8b6b266e2a5213dc5a715f508ee1a7939104fe19120d8c1b104f601d411d419183223e4a13fc1e50a1909ee87f838f00ea06c489a800d240108e61c69190845b169c65e42198b4e2f7a10bc543167106ae54789f9266a2c420d2c23b071d064603a90ac814f01ac05340ad843247ec056418588be17a40f54141869e11944438a268233180482f87c6808301042c640a988ca02a2013c0272751025e41d8662804f04640a08097066a076c01b80270bca09ea013c335004e06140c1888d20420fb20c2c51b09924c9c19a87b5004e03dc0c1888d100e107c4f241838bca069204bc1db030604640a08037035606442648413042e025c23286170f7649ac19786330309085e28d81910dda17942498617140635da0c8c19103570ca4013419189924c9c0c88af30356474c60741ab8bca08720c8c51b09924c9c0c886070826367c44787db0a9e4f440d587cf17fe2fac25d869707923de20d5caab04722b3a0c8c5e50926292450587cf13dd06160c281910356233c5ec941d16cd06ae656941d1781064628d86ed15e22a9c54c8caf0d920fac7b64185890a181c2f28d9f0ae62234447880720421f6c0c291d304562f6ca0e8b68830b146c376818515522a4436092b6830b132c0d582ef1eb9060e08c814103b600dc0c1818506520f0a0c2c0270785060e08c81410992104c0ed8037264e0644980809701862d840c289f1030627da0c2d31b162105060a0854d04bd05060c285490a9e1882071c5a715a103662d78be6812f0d440b4930101b2038c0a0839f012e073a0c2c119030a132401b81db045a085c13dc4930a6508b60138617207a475c2e3930127b64ccc88890ef264e1eec3aa93e0830b00dc116818484df1f5c3c9422d845a15245a1422d9686009c8eb89f916222a3c2f49339043b201c44681a4830b00dc5274183855a06143c94119a752060c0ed8119043a179424985550a6508760c184db03b609bc08c821d0aaa181c01384df203a28da10ec4c903221324303827b0766407414f855e832339041844183806e076c08c826f032209fc0c1855525f611f4013822d043a0932116c22d167509fe5b0818384f6155422c818284f74c9c2644273855a4bb2138c5a717f909be2a3811884cb179c2f48a8c849b169c5844183804e060a121c5e90bc62a1a0d0d3db2665060e4fc8a8f202a2c4208cc1a103b604640c184db1ba613aa120c3251535068601b819c832300dc59841838322185c0c181a10f8a330c702930123ae030c3768f9b048234ac601821d1a09090625e8c050732341a0d0d3271c09060e0c184c883233904264418386a205a498080e301b205041cf80970cce0ce208cc1a1004102861a7846f02d24c0414380a080ab167c003403780aa00dc2648c2721ba49ec120405580aa386c1264055861201540c88a1880ab090c0c8824d21ba015408c826508d609bc20b87a501f206440c1426f80aa0cea132c0070307060c55f41198486185c08c83650f750156126819100aa0994a2b87b501ee09bc55f426580aa090c12690dd0322001c2a382710307181499b8bd280ab090c126848b08d2015499287b50dba41bc3d280130392452a02ac24d04860644139818308d209fc20b8d9904f60e2c13284ab00a909960e581cd04c909fe39592e284f72d8c5c3931b170109ce06f824280ab1ca402a4271953a2af498d8ab684df3b8c131c0d1019e2f32126c191006e3182121c19104c508ee8fd8636832300dc26481911c36231c9a54191899200dc26d848b261643742cf80f8821b17fc8da828903f500de01b823b182d00de11d8037099204340988abe821b00dc264823b021904c608886151c3e40b4219818b03220504181804b026104362f4847d118e043464040c18532456c11381610b8e0302120c76d0002307c3b18c46847700dc24a86170aaa1f0c2648107118e167c6968ca507ce3dd420a8649177108ce2cf85a715b5041e247834f268210240c9944904de041a086c605281101be81e930101c603640864037806e305c0378037141d01be01b806f061208cc9938240846713241198ab480df00dc184806e83b7169c620406f80de2ad426491d704860932037cbcb18a2245c3a28c40806f00dc0378a18806f0c2401b806f03b611dc30086150f1e12540f086170992037c8379349273a4e6c31e81430176467c82f81ac83b70c240ed403780de00dc50b847d14260c1a01bc30900de08ec13880df08fa323401b8c730d92) (ReplayFast.packedGroup 6 0x406401c846d01b6169c66340db8c0e036c11683b70a9e06d465c40db8c0e00d462f8c590d82367c44787db0a9e0c9462b870f0d362dfa01cc037006a039423981f522b6178480c92ab1c8200e406d81091b5a322206dc109006a153c19288031b6a31c463c8c67170e12ec34d8f79234a3dfa01cc037006a039423981f5029a456c2f092ab1c82030401c8b231b162d7201cc03522b617842e2822720324aac1898e410182049c22880390c5611f41b182670c0a2d2c5a980db0b4a09e459b412783b62c942878b1c806f2b2c01b8127033a15249d8419d8c0e11440f683631569049e54788c70a9e067201bc0370c0e049c6cf889510ca00d49fa824083db0c4c01a4037806a00dc54741b58b4a332201ccb4105a600e20cec03501822ba42ce8ace82c7088c0b14191881208ea065c483019505c622d8170831f11942c2418588be162a071d49f01c5044e240827280a70044029410fa81629c202ace4100a90436234810c820f043c083410b83b63052013c35b004d036e06d810a81c7110c0f6401b83c6006a01bc313006d01d65038f9880e701d48554035889200d408985a7036a01cc0718c7b0dde0cc423480351b32348c104893c80e7061408985a700e600d430b80e30dde0644303819d03fa347c3a3818e83fb00d42d3818501c601cc08981b508d20644303819d28f607f418b8c3f09264bc43ae41fd88d236645d981fd042d067663c947b18ed064658f8b4916964854137819d0d2e4c6c59985431675038e08985a7036a061401a804720de038c0c880c30eba310418b8bb50412085e1d18f548323169c0c841b580e6169c5a681850c0e06d20c2c1850a65082663d8223176907f663c8223176506d699b8ae28363184402041a58a324cca0c7c7bb1f49061e0c7819b06b106160c2856104bd06160898035030a4b9c1af86ef0dda06c420b81b5030e169c68f8c7719fa06920d8c113030a4b9c01a825f06be1bb437780a303ae061c2d38d1f18ee33f43a3859f1fb634541f0819b195d061e2d38113030a0d7c0c8832f030d06b63438296832300d463d4187832248546914185822606c407184eb030a105c30383470a9206b20c2c4eb01c64ea412f80a30caa06140cd8483030d061630381d903ae05340bd9129030906c603980350b4e16bc55c8b1f18c6181c1a3854318d506b66808bab0ce62b620d5c59b1a4506965d8874704463ee20cecb15062e2bea0c1c3f704461a647d892731fa9049e2a48ad88227136c0ce81830c0e17940898126833b067431381a4824f067409341a58b4e2fb20cec18309ba06720c1c03500e60674593839710c621640c1419f833640da0cec6270a09064e17e90e083171b1496f4119991a0464658416d8d86344a0b5c59b1699058e1fb93ea8297103c26b41318a2a0622089c1130c3104a666f88cf19e5049e01a8bd282330f6c0b1411388fe0f7a084c45128f9038e039819c81bf0f0451b4073826204a410780df01c628f46918bff1a024c6c6204031805e12440f0878f264a1804084847702c24e7415b844f0e6e06b4018400d801a059c15d807281c7038c09880df02ba4cfc83784770c024e7405d932502c24d243c781e1006a185c30a83650226417c08c863d0e3e4432017c51f005e062c1e58126805f12441048eff02c200bc2e6814a825304c407180df025205ac86e933f042233045128be3184e057498d8cda82d704c40718597012504a606f813101c600d4273859701264cfc99e8211268a03f40ae8479006e05ac24e885d10c240843f98129252e30440698d1282d7292c507829d1439037e06f80e2826304c4071c5a709d617a49d490dd041e038c6658bff202a3102071c5a701c628f20b4c40f2659038e41780e3041e05a470d80370a92332c5ff8ca11a0211ec1ed90ae82d3083c01b80e30ea6116c403885d02d2165c01b819f079e05ac24d819307b20fbc2d2816c833f4d1401b84470a1105b633881d701462e720b5c4471836086c5ea40e39c36083c463882f01c62ba20b4ce1b0b36231c66740e381c640b40bd8aab15862b2c55a83db02da222442d40e3841e00da01ac35b006a167c01340a1833e2fd202ac409014100d6264805502d2097c9d4829f0c9a00d206cc34f20f901561078055162201540718dd300aa05ac10c405581b206ac0d2820f01b2090c10781b1275e01541a690130b8215740fe40558992123402a8321006907f61a68b2b0a262d0a0d8c31f1661069606c81a50357083c54741a5834a083c06c8b5f169a0dcc5a185a5042d069606c820f04862cc418e821d035503662758dd301b22b2c0b5c31d062e00d206cc5a70c0e0d1c99b8a3d063a369c2a18cbc815b02940eb405584ae2e2a01ac4c900aa02b401a93271452167c0d28a3e815b132402a9327099200d405681fd06a206c406c8607266d03660b580d883fb181c2cf85a704664cdc5fb41b186a205ac56640e38b4e2a82056c03500f6083c1269429019e403499c4055815a132430b805508de038c26d4055806a132402a835102d6097a06cc5a701b106961a8816b828e045c2a180f681c7104c9fd40ad81c61324056816908de00d42cf800706a205ac2f085e70bc633fc0fe80eb0b5e026c673416b9b6a149413840e3892a083c05684c923ae093a056cfa9015a374c8018acd0a86038a056c20f04ca)))) (q (q (q (ReplayFast.packedGroup 6 0x24c00a80b10332004c2fd90190c16187c3dc84b3256a152c95084e30d5e007c262901704aa077c243840d05be0b6c1e2803501c616ac691874718f5013e0278bb30e8e2e0a027c7450e922e1a01ac6af0dde038c0848ff509d23faa00ac013002a0cac01a4015802a004c259802f01260df42b2932520de15b40b080dd004a013c38986cc809f10343b381d7018e1c0c03684fe806b009c0be4015804e004c0178093009e1bbc46b801502c202241b590790b8a441401a4089805e4a840494035865600d2041c027177d00d61918034809f00bc049801320de4c940b0836b02be0df42c34035804e070c3578f8e802b089c23981f903ea13f42ad4013811202c41138015002603cc0098089005e024c30585fb0c3e00d418a87bc806b004c1588089005e024c2fd80b1033211cc0fc81df0f1e4a642a592a109c6013c3b3876504b643cc187808f0a0e491c071808f08e61e3c15881df21e615b401a810901060ff41f98b8882131a5c34e8bc281c709ac5d2403588e61e3c15881df21e6038c0848083006a0fdc63041098d2e2312071c26b1721020e04184e91f9d004e04485510112004c064c5fb005e024c30587bd0c3d004e0178093011202c40cc84730bf607e480b81df0f1e15b400992a1058a159c06481210e260b5c0fb40c9805e024c05881992532405c16285d525421e3c0ef853121de4cbc1da80c68113056401381090112030601386ef11ae1efc7d24089804e06d40ac906f0186004c6aa854d011230ac2d58c3a8113009c6aa854d01122d1c2d58b348113009c64380ff07e61fd2017c027005e4ca40448142805f00bc11640318bda517a017c031018200bc0719281029a051406481ab08ba1d1c2cd8ca1169a0d141f087a32071038e18f87b7222a008c188829281930c5c18f930f0622103437781ab0e8e166c6908bb503062ffa018c02f0aa2030408c820f0192038c01887631656076c65040318aea038c3b681190f2a1ef43a3803082330324071802f023a1ef408c8c9716c10466228860902310476060817902d61bdc30483f308a232bc16c934f1942217c3a4854b0fb2326434b863881c7038c3ca87bd0491038e071802f252605aa071c1ed01c641bc0d540e381920474017859b01c6348a08ec0c1091a00bc2fd81df08e60ac405881f904b60c3c0a681270e9204741a18213089e1ef472f41278c120fcc228901f093e03f45da8861061a1a643ed9362823b11fc1f984510e920dbc423924481c7011c1a080c10aea0db420780e301d602649c88ded05d6052a071c0c106da11dc3c7848d0bf615d40ef85bf273a0eec05d856b097103262cd8cca805f0874017857500b3009c1a9402f818200bc02c879508d24e0c9354059805e030418f840d06220c5c064802f264a05842068469018215d40ef812700b24e446f68357219204740714127805e0304188831f0b36049a064c027177a302c69888d70dde060a018c6ef200d00be01380c1019200bc0da803107e6204c6768233804e3472064c0310e8e009c0ac81b5006203240b183f3273d058e0138c0c8193009c06081b500621174064881307e64eb49664031804e03040b180c9006234d20b1c027018205641198cd51aaa30341f988131cb22184419831b177e058c2a68cf08467009c0ac80c102130c546aa40c182124ca4060822d8b3631ea10ec027190d086e01380888433009c51c4209804e3312103c02718e9030610380c1041205142a8833c842f009c68792d71819082601380c10aea49ec1a94207802603020fec0271aa9067683784770c02077c1e840c183fa067406082c307e633b45a641fd8c12067416180c108ba0fcc0fe901d1d3e31020fec0c1033a0b0c1f98ced1479076e2f688f6833b076c2a8819c83b706740da802703b6166c5a341db804e0304195857502b2076c1a94133804e04ca0edc02706b61e5437788d708d21174243840d066236640ed88cd252e2fe46a68bae83b7009c30481dd0f12406c41f81851b9e03fc103817b085e214c1568c0c836b009c66a419d833a166c620419d833a06d40f680c103b649c4061859b17fe0ab43a392b083b7076c0f6c59b1a41076e80c845d0b36340481186970a9633a20dac19d01820cf422e90190b36331c65e90230d2e152c65a419d804e03043ca844d0287009c2cd8a38818303040a18185804e3132060c551018105660138a44818303040a181591882152c2cc8c2e82b3009c24a8d551419050e060816b08a2182480e859b147904ce2018bd682430c2ca0d40c181821514084c0270b363472060c027021204cc09084690f6a0cc49358551004e29145ad8c4d04962efc65580ff018104ce013855119a904862a88d3482130d6c08481210b36348c093c02707523472090c33d0213166c6658d23004e34743db91f6806b0c3c1888b98804f009c01a40fb83ca048201ac309006a1322071c0e302b1013e30884ff0e020102025c68707a5004e0278161047e012c009836a809f089c07d843b08e607d402781f8809718540b38161047e039c025400da67e050c0ca800c81cb403c09940db88a24b52065c45114e900de1568184804f13242a78035062600d419485af006e079c65d8c2f08fa102c2cf80270b7500de2aa803681830d141ee80ca806f00d41948036807315a413c4037806a00dc0608e412556) (ReplayFast.packedGroup 6 0xaa21bfd2a90d8649c43178aac85231b0c3ca80bd05220e9495485ad155d0a4630790dd20661cb40038f990ec6307a13bce8b1db6049478141a38c52068a07dc1e101f507ee1988317189d05b61e080cf15b1028605081fb0d8a05b20fdc4ad1a2107d61eb8b070d862d020a2ca03222a0bbc12d86c5060d047e6c3923f0705029e23486010f6a1c8c842403d807a029a086c5ad074902f605e827721ba0e940a28e1b01d316b410c40bd828a0434234848b04ee184c77f80e903f617240fa812321ba0e949ca84b505224d1416a80e304660e8410e8323017a45ec041808506220e2ca208184821b09dc0868291028a047c08481632636038a0dec4ab0379047e13b84b5028a047c0c240bd83be04d405e837e837b3db474581bd1e3d09de70d8093005e0e940a28276878f09dc1d243c5876e099a072c0d10be603921e1c59b04110ef610d8278877706d41dc83f304390ee610d8158876f0ffc0da43b58aaa070e3e281c2853315541da422b825a0aec14c822b05690ed602883290f8a0c942a781c38d5e070c7c943b388ae4b2a175c4f510ce221417543af8c0621e21d6c1b303ce3972013c02727890eae0138a6e80c3009c0304051804e01421d4c0270ca50e96013853e8733009c31d4397804e11320adc02702b50e4601390968387009c0e1438d804e2112062c02701890e1e0138410870b009c46b437d804e204a1b8c0271a150dbe013862486d7009c1d24365804e4e8a1b1c027279d0d7e013938e86b3009c52e4357804e286a1a9c02714190d1e0138bc88687009c58c431b804e2992189c02718950c2601389d4860f009c5204303804e34c2180c0271a190bf60138aec85eb009c51142ef804e28c2175c0270b690b960138c1c85bf009c56042dd804e315216dc02719350b660138c9285af009c65442d5804e32aa169c02719f50b3e0138b468593009c53c42c5804e346a15dc02715150ad60138b3e8567009c594429f804e2c8214ec027165d0a660138b568527009c6694289804e32fa143c02717a10a160138c6e84f7009c50a4279804e29a2139c02718b909c60138c8484df009c5364267804e2a0a132c0271499097e0138a8084b7009c5024255804e2f5a128c0271815093e0138b0c849b009c5f8424b804e2f82124c0271811090e0138bf88483009c52b423f804e2e1211dc02716e908de0138b64845b009c57f4227804e2e3210ac027172907e60138bbc83e7009c55241ed804e2b220edc02715a907260138aba8357009c56e419d804e27b20c9c027175d062e0138a968313009c5d4417d804e2eea0bcc02713f505ae01389e282d3009c521415f804e30d20aec0271565052e0138c248287009c575413f804e3462097c027194d04b60138b58824f009c6774121804e2d6a08ec0271a6504260138d0e81c7009c69a40c98b9e131205bc0b7025e38f2058d08d26d1023e2fd903d009101fe38287bc80fb009c57740498166154401580c9016500d603f808e805702cc2a280b3005600bc049860b0026094401a807d20de4c943c7819d08f201ec061814d00920464273813f0259023e7ef8fd50efa3ffa03fc73f0eea3f7c3c18fd680fb02941a04035a64a00ac0e680350d62004c01780930166182c12893250056071c0e6815d20de50bc9a4878f08ee00d42fd854b0156187c3d0807b03be148c2ef8567139e030c03f857f0a821bc403e8119011e33d464583f30429023e0478c6901120fcc7b6408fa8ba22ec3ee812c81134bdc5f5407d802600bc04980b30c160944992906f0a96030c0a6804980fa012203fc1690679012650f85ab144100ae017809303be02cc30585fb0f1e004c83793490a46177c2b3825108ee00ac163875b03ee14b44a4854b011d00ae04480b320de17ec23b8013005e024c01581f70a5a182c12889490d7601241ec81df0f1e4d2429185df0ace4c940a680b10ed6038c6578c8b1a421d2403f40e381c6510c45e40e38e1e0ebc0714089811202cc83785fb08ee004c0178093005607dc296860b04a2077c3c793490a46177c2b389cf19b231846658cc119761d2425d86971fd5038e0718f8e805702cc9928049039211dc83785fb005e024c0ef860b0f1e004c9a485230bbe159c4e7814d008e094430f873f0f424d0c3ad8643011204243b58545023248d40158caf00ff139c0c98c8a805701fc34b802b1ef101fe00087791eb63e2c7a58e891e6601fc36283ab1929046666585ab1975042601780930c160944058c40f068102262a580b280fb282c51b8a491432062c51e4049816611dc83785fb005e024c0ef860b0f1e004c9a485230bbe159c4e781d70092066c2c1858109e6314c8244035805e024c99281c700fa0b1c01a871b01121f1a01ac2c7006a02c2079c1df03e650bc87480f509fe02ec2bf40b381e602cc01389a481e71efc059c02f0126004c724910d25c2198491f906f0c02077c07986db0dba057405d80b281e74c8c31f40e38ef20002024d06f26924c940b083c7017618043c781df03ae14dc024851081ab009c3408cc480fb0b1c88684770c0200bc04981df268648fc03e82cf0311031e0138cf08163023c834862281131d6c2b3873322f900d60528236802b009c06a401380260c44009802f0126005430585fb0162187c0cc87b909c64a8401a911309fe12ac0634035805e)) (q (ReplayFast.packedGroup 6 0x15bc17540b7842206540599293267e046c31a8115267a10ec00685450072231c86e813d03a24c6405b80e7028e02740d681a10372069c0de85ab1726091c61141bd9dce13a429d8ee883732e4465a8a1f184237e4123856f1dcd06860d08b91143e30846fc8438834306840d3c5ab144232f40688ac683433b24274853b1d9504f60ca80b325264cfc0068039118e4374309813d0342152c0eb83d9035a069c62b85ab18b506b664785ab1921069e1a2854b0a8a14ec2c880410d0613cc65a8cb3143e2b1406881ee83434cfc0ca8613007e06463e680e682b7027407340b3a1ba231c0ad80b303424d140c841a18422069c0d08184834f4374463815b034702cc03e41a188fa11540ad90dd118e0eec24d885d100e068413d87530431068623e84550936217440381fd2786065e2a38187830e17bc169415b82b6065499f813d03a1056e99f807b06a2231c108811501ce051c04e90dd06b60eec10d815b07220bd41a993f50d3a21844198281048a091c0d38356807306542e78038832309cc0f682d9072608220aec15d05bd061e22a940503d60a140ab82d280734cfc08a80e700724d141d786d483070a2414283db05b505f640184c5008607520bcc455279a07aa0b8ccd11c25032e82a80ca82bb501416d408d803a0bd438281fc803b007470d81b4803b05c40ae847d003a023406cc14102c5007603e806102e2007406c85ed0be20b4a06cc06100de0e940b887050282057423e882f02f2036416a417988ae0144555825500de00741d28371049a0f94327415d82e201840a0820f068e05e40ae806f003a0c6c0af85f101b220bc1724179841e05041a38171011a05c41078141068e018470d835f020e0f144404175880e2e6a0b8c05101c505a67cd8d651f4905162fc852e8283153c19683250652154c02881c2827704ec0df81b91cf5022e2f6808a826f4b3c262902f001504d622a8380822f11ec2eb40f180a20c0a074c56902e90366361846108f60f94965409584a2014412d403d880e0362002c185000a04dc18f8396800b061409b80f3007a020c0a0809501e2005c18f80c509521e3c00283f701d20872078c09507ee0ef204ac141063e03143c784a9002e0014188848902d202541ac869901e2045c9929349026a09e498a82ed09c904d618f818f0269045e34c831106b212a400b8005063e0c74a1383a304f2063c1a78e25110e15f2078d06f04ca033c7728eeb0446063c13c4095802e05140789453000a005c18f86af012a027c31b8e831da60bfc0928efc812b0c7c06286af0912005c254878f012a00140748117004a051c0cb90c2812b078c15f8d3f012903c600b8145063a0c44a299141063e031418e83110f1e12a400b800502e203c40f282b70ca203a486180030c6d05c602286e0828b005c18f831d005e024c0cd825d052e514a0a0c31f002e001418880c5043605041fb828707460fac16e41419e8a05040b1403d830a04dc0798017000a0c4401e814502c505a610d838d1e8905160d9808306d6086c7a281418446087201ec185063e04dc0798017000a0c4410d803d028202142008f451d060e3434c86511ed505060f381b3030e08fa01ec0f3030a04dc10d81b3063e031400b8005063a0c44041803d03920e8c0f9403d807a18dc0d690fe807b4c9401e866904d60bb41e9413584fe47341a781df026a050444380690af904de0fd818481d306448e64017863a0c7c008c4ab001303140ac4005863e0c741888489002204dc25584a71aba03141838179028a001407492ef0cca4bfc182800905f20bec15c8017034103a6a30816902e2104c074816a82e3096c0bc921504f5051635d8144826f0c7c18881a325de1d64939927523c649e410280c50952366409b817d02e209240a18c8b019e06f40ab813e82e34bbc93c817d23c649d4939822103061b0c0f98287048605c43a687e902ae09f47944183a5de49e40be927303060a1c94e824283074bbc93c817d23c649d493987590d8a060c13882fd019e0b140ab81bd9d9a3b1c13e8e6a8307002c14282d30e92060a0bec17d046e1b143618189001607e209bc31f040a031418881a30eb24bbc254927523c606f409b8d9924e608e40c580cf1db508e67458f6d04fa3e2a09bd2ef1b92478c93a9273002208dc1ac8137039e513417b8002840b0c440d1927925de0c7c18e8205028b096c18381450d8605a4235800a840b068c18e827b02f20c4493c91e324ea49cc9778011026e513417b82051fba3cac1b49004840b372425481bd0006073c0b541fb863a05620d1c31d07710686244839d03460814186821f226901ce40f80730c6d03ce18b80f30309061e0a883f90cf5058683793490a464c940b081a1085a03aa079c0bb062e098462840bb862e0c8c5e580bb03f61b0c3ca832306620d7205dc32f062e283c0fd86c30f2a0c8c19883170a8a1bb405d92710c5e4aa455640bb8a8a0c5c191832f03f6129425584a906621e54376829104720e9430686c31b92118407b93f1250217ec9ce802f207a152c0b380bb0172001c00f844f24ba1cf41858187033e0a341e980f30de21ebc81285ed186108e63618dc908c206cc1bf80f727e250bc9ed92810bf64e7402280bb017205d41bc838318621d146e582391f2d0e0e30687af20461bc434980630a82087c844854b0dbe) (ReplayFast.packedGroup 6 0x33dc2f8816511261e5c3a2831117cd059646a87db256e0c5c5d240bb99c633dc59c8c2f0be210c203fc0bb027e01fa09dc13b027f02ec3db813e827733dc3608ce281771c142a9813b027e02f493880bb06221bb40878f9a8177030c05d8ce319ee28b42208b3881771c146168c2901761b0419d82e11f3504fe0408cba827702042b88cba821f043c36086c317c9020609f808d145a049c09d80c7001a020459c413b8276031a0aec551018d053e2a280c68103151404041478bda17c466e413f8aa6031a09dc55119e902060408ce2824f33ac2cd8ce8824b279c5048ab68217098c4ff40fd94122b440678bec81bb04ec1d240898112099413c8157059102261d5813f039102063828495011202043de810a811311fc117812701031254091847f0e0a423c56781fd011e0e941ff808101fa053a040c70508fe423c567849503fa048c04783a507fe127c43087f3011202040a34089874a2e9404282ca8103127c42f808110c21f6c42e884b106e216c80d847f211e2b3c09280dd061e02220a3c3ff093e21843f9847f211e2b3c1ba8c2e824b060464c817b091a0c3c12b851717d6022427382ab0889042e23f822f19ee1254091847f211e2b3c04783a507fe127c42d901b10be020442e884b25c21aec06e84950246023c1d281bb07fe127c43087f30595037610182010b7a16dc29080c3024a07143524073895608a202cc0f70dda042c76d400381ba0a640ad840d00b20594134815d01ba0a64233831102da04840a3816b1dfa36f46dc93670f16430ca1a800300e60e3a0b6c29901ba056402c8311081a0594134815d043a048403e814701ca04240b58efd0a86519a0b5c15d043a0fdc0b24059a4f601620b2c3230105057614c83b881bb0a642598013005e4c0404980dd073e0dda02cd0dd00b1056e03e82d502b2086c10e8393046504f6112874b0d8e05fa097c12f1915045e1cc8288816702cc0b283c68197115c230824a8167086c17a835708f605ac1f28457093221748108e09043100ae09e826701c602cc08e802b02b6034c19580b302460474071802b02b6086c06980130196036e06d827308aa072206dc45108b607b2065c02b023a02cc071815b0436048c06980130196036c16d828903b60a1423d859305a5036e059802b02b60474071821b0246034c00980cb01b60b7413981c9280a415408b40db823a02cc071802b02b6034c10d81230026032c18a80db02da01f206dc2d902ba0b94403885d01b505b66d4880710ba045c0da40cb870e08fc1138189031608540658da881a7020c10d816f01a60e1c20d815281a7086c0b780d3024603dc3da846b063e001441a8ecf02e205b4768417187164c2402d801482df048c053804882db091c099c13305b9056e2a3811c805704742a3811d0166038c0ad841702461054015816d01ee034c269416d864e04720adc0e301660474198815a81a7048c069415b82460eec10d802b064e054e09180f701a63b4a059c0b301c502fe05f844e81a72824069824c828f056407f8184828700640104137843605bc13941358c5a396a097c7470e92347a096c21d07ee020a08dc5f900a104560fc82370316233c0c440d7803a04b2069c0d305de035c0ce40d381a6033c0ed40df857a05b406f41118cf245d2046c08d0749043e67086c517d1042e50489e881db00642a5800d01c30e9405bc5b3011902d626193871bfd02362d68ce8807306d423e81848033006405e80b703fa1534006810e80334d1400c808d0355006600683a5003202d401c8429101221243a383a6816b00341d2803900320dec16f408d801a006401c8f2d04ca0e8416f401980320724006827900724b4c103403980fa00e404680b700320034188832b0646001406284ab268a0e2c0b980b504f20b74103823f07d20eb205ac0b504de251412040b582a20e2478c4039801a4d14107808d022a006401c80c3016a042c14240b5801a03b407081a9016a05cc25f410b874a0a241af8134807300349a2820f003200e413c810b05ba09cc23e83e5022100e60069345041e045400c8039074a0a240c1835f11da0b4a01cc45b041e0234006811b04be0b14149831302a200e208dc01903c2145423a85fd20b61b942a19075026e1304098408d816e003404680cf06b216b4121408d822a02dc0918019001a046c38280c5025e0e9414280f703d202341fc84ab1da504fe0a98206827b16b4119412f801a150c087411b801a0e9408d85470b5a04fa08dc109022b046c08a80fd016e039403e4115822a02dc309939303f9046e00c821c822b006410e807d016e00341d2845b1b52202c3f980d10896153406340f1810a020a05bc159003a02dc2aa80f0822323b410340b782b2044400c800d074a155471b801d191604bc1d0813e816701440ac40198772050400683a50772386c1db83b9022238dc70d81b506de059400e80190a8e050c476813e80330ee40888e371c3606d41b78165003a0144059814301e20dc400c40b38aaa0ee2020c78901c500e62f78170801b02cc0ca811b022a051c04e81d707b204f499f814d016e4a4c99e8479001a151401c88c70c2614ec2c880410d0613cc5678a2d02f241442f78cdc828f4cfc0ca8613032104f608a933d08764cfc0ca81d12632056a08dc54b0165045605988c70422154486e833e81cf))) (q (q (ReplayFast.packedGroup 6 0x8ca018c14102c605042a4805102220dc4376811d00c20074018830119b60cbc002803305fa01541d281f9080a04740c786748067044c331403182821524028811106e208cc3768031000a052c18c809480630444173801d036a0cbc054401d8a9201840a0803300620104065801d0512092c14e86c91126083c46a814b10760ab4166811700de02ca00ec03100821524030814100ae007415a824f05660ea444983e506660c6446a83a5023a0d0c41d86630bba192c15d401d80ae007408e833306c5015e0a085490062010411985ed00ae0474190835f1aad015e0208051003a07d41b283b28083014406b802a806300cc2a4823300c201440a0804100ae12142aa811d06e204040188e590bb62174061902102520c0404b81048063050403082330a9200cc02080570aaa0404028803107ce0b5a082c37305f900c608e8485006104060288371023a336c14485ed08c21e7446a883b0cc64b940f680c3012f4c040864057808207fc01985490466015c3828333064200ac11d814b004e057c17285ed07c61b241d94057808207fc019823300a2047402b83190626052c01382e50bda11841f3812c80af152402881410dda0dc4019823300ae336c04ac215023a1f143a28699200a50347fe4057806605042a4805106e20474020847f00ae0b5c0fc83e31cb20414430405783fe01441b1813a80830504019824b08fe048c04a82550466010408e8333011608da020c2330282048c04a85ed049611fc2a4824d0d820f9c1d940338a9208cc0288141065e001419a811d06e2007404b81630212038c23082ad008212140ee85eb0226224c02b88d101060c2416a813d119a0bcc019883f055e214c37a8100822720ec46a889301c5025e08e813704560ad415d824f012e2352080c11306920d2c0804111866a06d206ac1490e1d02a6092806100a21eec05440a388c6118455540498146012420980d502e231ea07ec17115c5035600b804901aa1abc07e8111025e05ec31884130dde05c469187471f1d04be00b804901fa18c420981cd250210341ec804f178a2a6c5c48b8f0bea4b0c0ab8bb48223012400b841301aa03f431886af0dde04bc5e1814f1f1d03f600b8545009212ac00b804901aa104c13091e90d5e02c437786af07aa3882073c55b254901260518049002e15148f440498092035405186ae8093012405180170396154c05883d500020084060857b02f23cba058c1111f0205947bc404981aa028c35780170a8a47a4099817f0272048c0d981cd0aea035405186af002e15148f480e7003e182c02485f9016203f408884e11d4a14d42ef8567068211d403c926881fb048c0588f1d1ef23b642b7816501fa3e0423a84e11d4a14d493484f90bbd05fe0e68017014615148f480d50d5e154c52481491e3a3de42b78a3c827303543de40e79b2636fc0738dc482673dfc0bc8f92822305ac0bc8f7681ab154400b40c18af63cca051c54b002d012600b808f039a04e487e4017802e49ec1ec80170812103406080a30092036c0ac80d504e60a7c0e4847f092e217440394050a860a1206ac01701aa10340da40d5810603541be85930465035606080a3002e102420681a28183005c206840907b2030402480db02664d1406a8215031608b423f9177047e1d4c0c940d5802e102420680c102b2012403d80d502224fd442e880700fa50140c3411182b207b414480d1201a044206ac017081a035400b8409081a0304024817f02e206aa0bfc01702664d140bf8171059d05fe00b840902fe05c4103417f87b201ec00b8409081a03040248133029e036c23f849710c220cc141885f0fb218440e5823d031a088c162824320b61b9439f87870ec216443b4918d1af64fda099c017081a03040b780208183005c206840900a2030200bc01702b204cc20980608267005c0ac80a300a20ed200bc17f0246104c00191e3030604cc0418017000a4dd429341838826000c0918133010607342558017000a03149ba82470e0a01fc0c09487017a471400a86ef070a230c07f8f0c8303048c0ad413383020b6400184130266478c8de4181892a05640bfc21b0835016627b805882f71a6c02c417989ea01620b8c5ab00b105be2d0805882db13c402c416b89de01620b4c4ed00b10596274805882bb13ec02c414f8d3a01620a4c69700b1037e1e080de826f02f40904111a80a04da02ec05d0221051e0918048827f160c0a4410f821e500207dc0fb041903be32e80ee8277032c1b29053025104b636192ca825304747058371095e0b4a092c33902820cfa043c08700b1037e06f8bf48217042c092412783b207041d240dd83a2037208dc0510771043e08d85f90771017e02c805f1efd031e10d821c817713cc02c408d89760162040c21b025901660408cbb011a031c02c815d024e18c495285f70176104c087873f19c633dc67a86c102d1043e9f986b105361aba05dc127018e18c402c86ef1cae3e9203fc79508d649ac0154059829e031c3dc87b719c6016467b807f159e2fac67a83290e2e28b202cc2bd0176043c03f8acf119e01643e7831d185902ee03f8129159d01fe0a780c70aa233d40638ce3027e01fc0a380bb24e2030c09d8a2d25762fac0b2846111aa20ec18e931282cb224c3cb874517cd04fe09f8cf6817701fc93880c3017a04fc09d80bb19c6) (ReplayFast.packedGroup 6 0x4b1c84280790e6614a200cc019003600340cf809d081e066c2a8804b003e0144022861d006e3e4a028c00d0336151400d840f02fa02c2022c5350afe44cc21f40198032006c0cf809d081e066c6c783d2806f003401b801b03361514207817d0f0a3d9a01bc19b0036103c0228103041610fc006819f013a4dfc2a28019029201445248d11011a00dc191930f17f6347c98d80f2806f023c00f803706da133c0bb40518aa20032022c01b033e027400c8d8e806f05245248d11011a2b7c66393c31879006e00680190336006c204940f03ae1544988806b20e2289c092401b801a151400c819b0036075c9bf88b1262217ec047803708d2504a00dc00d0a8a0064308819b081a01240e888030aa2012c05d85390a760d0409282b1091a0c341df83b101ce163c3de85d9042500662a9800d801a006c03a801d012e0eeca0b400d80a200640288159003601d403d800d0336121c00180050056048403b8099051a0f341aa804500fa41bc0758562808b03fc6c885b72022058a00dc08b014211ac08d878f003a000c2068487001a066c002802b00ee0b9c004804b039e028c8f987a1268e48fc154801b22420964022807d20de059c07580a6808b079c0bb80bb008a14d483a85628147066c045802b023a012c050811b014608cc3a4821c814f43a40d28024814705247c740a1803a022c04bd08b00560022045c01d0031012e357840f0016012a041cff902ca3fc2040c15d00b23fb2025c06500961a9a03bc01d000a00ac8e14075881e0122032c6af001641a200cc159003207f202ecf3f0af63fea01dc1590186033c83d807c802b15542a881590a8e017401d8065002a0cda032c5510aaa0cac00c403b866200ea02ec31f007715442aa801880733f440418fcc806f4ca40094033a4f600da00bc123002e00660198019078e0ee40ac814702b600cc01c83c3028500e61dc8159028e036c01d83bb007201f424b885d100e50140cb403ba79600ce1dc803301b601f41dd81b506fa125c42e8807043a1d4c119403382b2051c019402d810201f2005c0b300160a8c32f865d0cb61a8c13482a5051e00ec7578ff11f863ed4016922b103640ac85a88751fe601947f4853b0a72458402e8fee80cb18a4316911d2236019201dc65d0152196c32f865d0a7614e402c8e7300763a8a02ec67900ba482477b4023a12a01da005c00b014e183432c80a11b921a8c32e862d0a8a154c011928124e211a402283230a4603d4a178097017201d46e4801f054a1294045844f20da0c2c0cf80e880eb029c32c865f054602846e486a3003e196c06580748047154c2a280a70cb6008c050865d0cb21a843518693064603dc152808b0a7609dc524870f116a408452580a326c24b144f540758c0601d2053c0a10546196432d86a10d461f0c3de81f7086a10cc03a81350c0603840cf819b052a0f32050c6590cb602cc00580a1021e0b1c0fb81450f6e1514053855302161e0c07b865b1dbd029e21b84330aa6197c32e865b0d421a8c152828f067a02fc053853b1a9d02fe1b380bf1cfd028635087bd0016151419180a081974eec10f400b8cb2196c35086a30f761f0c235800a81671a8c151865d054a02ca05fc0591e8d015602a805902da3dda059ce8300b23d9a01dcea91d7a3afc7578e9b00ba00ec69d40a9815205b402c8fe881533ad40b28eae814f029c75681651d65029e0b680591fcd01960328230801701440058562812f18741294095835e013a014c28b0c16454401484b6812702fc2ef408b81163ac40b28eaa811701640b68fe480830104696408982d63a1a02dc05b1d11021630e8132810705a4754408182a2031a03fc14d02e901be8e1800480c33ae40bc8eae80b705e474240579d7205ac75a40559d0e0594742404d80021df4824402f805e024a020c763195d00c6058804d073500762a9801c80570cd400b855102b1005e2a38015802e005438280310f2a1ed403f802b006f03341d24031806e005c002832b066a010407b8031063e0cc402b84ab077228241c286ef00aa3bb41fb828680af005c195803100820cd407b83b900ad015650492d704e2088c02a405794120e141ca4037802e001419580310082282419a80f7066208dc0c982ad006e07e43a29164806f1c1408d87b500fe022426c40158aa2005419580310082282419a80f7063e0cc4002803707720156767926f24e6478c7688ed904ea39b201bc18b006e08da00ac015066215440414015802a005e1958031008228243dc832b066a209a00ac32b00620104504833501ee0c7c198800500aa0e9410d8015090a03fc00b826d02c60ab411182f103923eac420401786560cc4020803114120cd407b8e6d002e02040a94055836602141dc8e6d002a519402d4041866a15441dc833100aa0e94020840d014e0e1437780811ee101062a8800500aa01041d240558aa20014018833100aa03fc02b80f10255015e002832b0fde20dc053816306c2038a02ac551026d0106195821b06621c1401580d3070a085a018c5510211009e36280d4803b014407180d9006200742a4823300c201440a08033020e0104013805506e21b24199808b03110156018801d00c200cc0838041004e08cc2f68fbc8083018400e80330812015401884950a9201440a0832106320dc437687c5022a0ff47ee4033821a)) (q (ReplayFast.packedGroup 6 0x3f2000c00100160044001800501c1000e0f3805d000611fc048801b1a01000e660804717c6009ca114001801600440038003000200241d28025001e00dc02a880f11b2003401b92890089003e0008009074a00940038003009e336a004c0010006001c004800f000e000c0008cda801f001c00092d3009e32f2004c059006e010c024801e800f000c00283a500b2001c191831124523a240a4814f008600c4015804b00b5001e002800e8007002c0048005074a016401780031d2600140ff801d000d000e011802f0032000c00a4023800a0e9402c800f1a8900661919228802b0014016800f86462842004c00100160462000c0010016079c0b88038800311fc00083e707e60ff402b84551c1a21744038d01193a31cc5d585ef1c7e05d2000c01508ea11fc02980430f1e005c00580350292002400c80011ed636e4011800e802b11fc1d283ff00a60b42001c4e1002e1e3c84a8002802700cc009400d802a003201cc01500d200fa00ec01d0071000e0198002803f007c01f405d803a037a02dc4b1007d0166043803e80af423c01f4055a85a00fa029d051007d0146a02803e809f1c5c01f404d9caa00fa025c0ff007d0126068803e808f005466c4045802a331a021c0151a2100de00a8cd68013015400480368083002c05b403f803a002c0b88a3c8077002c0b74035802e02d2018c01516ed00ae00a8bc0804b00146604021803a0014025401383ca024a006c4550049001e003800d0366398c0d98013003a0084006802b007e135402f402b80563cea009c01d001a3cec0098007036602bc153802a800f003400383a480270034009806680573dd40db8f24804300340218030801b0034010802b00ae05740b68ff6805701640264021801a013402d8e20801b00ac26680a90042494c00640218056005400e8f3b0af200d401480208057005400e8f3b00f23ad40dd803500520084032805c805300141d240238d0a008a012c46319ad006e706905527dd00660e580068027071c003c00b0003001c266801921020f54009801d00da41b400280210002030400a81490081004e03a83d2800f00540038065003a00142c885770041001e00880c901610016028800b003a00140b78006801f005401240098a0601e2002c0150012002c0358035000a16040244009801600240078019099a02c2007c0110a1647a2004c00f0826105c00486ff081a0114255803b0b8a00a404a8045001e104c0394009801e011400981d1252a00242558fa48013003c20b8413008a013c00981d1001e103420b800922a2104c0d784ab094649d4023806325ea014a009c00f0012104c02285890dde12ac710400f8036003c009806f0075003e0ec81d70332006c32281e5001e002c9e8802b0099006e0eb81d9008a0044377800b1006006c004406f802207640eb81990c8a0794007800b00574f44004802b212901a65718d231a421c5c680402d805a3a240b68f8080cf007415280ae80c300740104025804a001202dc01105810166008916110060372026c08100c100e640090b0806f00e401b805a8073057402d403780b23de2016c15d011100963288011006600b4015802500a900b63948d530c520044019802d002e1944261803724aa00e43bb808280931ca43578049054a0152024c7290c521abc15182a520ae0762012d10701de009201bc683000100960168f1b024d00660128019014a0274018c01109890096018801900920a8400780a5013202740338535006e174401281e50afe0132024c031003202940584031854a0066018807100d201b404d801900de02c2018c04900ee00fc0e9809f0062162402680798d0a00540024031813e48a4024809f006101de00e800b015501c603b801d00e201247b4407783e2007403887851f0101c6021806d0a0202aa037c5910d0606c2035c037000a01940aa4035800a0194311401b8b1200d2001c01b000500a6014800280cf0214001406381ce000a028c2610005012e0478002808f172c00140458c62000a01dd2a5000500de305800280671834001402f8f6e000a016c61f000500ae30e8002802f17e400140138bee000a008c5450005003e0318002801b003473c8e7c801b06fc0dd8f148017152c00140098a2202ea002c6af00161a9a001c003003a0562001c017001e07f4063807d00060604019804501ca0422001c1fd0012000c0628123030200cc206806f000a03e40cd80ad001900160fe80090006048c00280450242121430481630076499a004c3a5043606cc007802d00a2048c00487c3001e086c0b980111e31003e09180090f86003c3dd401180560042007c00f024600ac2b88008801f1edc300812308d2003c3d886cd006d003e01787b7094a41bc0078123000a0b9c07d807100ce4d2499284ab023618043c781df0026011c3b8807700960aa41e9800b0262455a009c02f0f6e048c00282e7017a4c9408d80130b5100be01787b7017a001408d812101fe12ac77e805104cd012e23481df023d00be3db87b50246012c00282e70f8e046c25093430e061edc001802f0f6a02f40b0806e80971e8436687b7009501461fc821c8097048c01bc02b0236180483c82e3269200243d0804b006e14b43b8404b817a0564022c00501fe048201bcef91e0e12ac77e83670439009e6248026803f4034701401b88ea) (q (ReplayFast.packedGroup 2 0x1040008007074a008484d8a8e800f010400093f508f210941a682c3074a2c1424f840f06da0fcc593834f05d200f49c88b4d027e001c40788d91c122d8400b878f08e2004c11a4007808200041d28021151e17bc02681eb00fe2c42002c0410051000e42e880700a10006005800100420382000c0010016) (ReplayFast.packedGroup 1 0x301da0002001c00500760182000c011000a0004004802116622a3c5a18003000d002602083a4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29554 : (runProg 6 (evenMask 217) (s29554,get4 s29554 0) p29554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h80 h88 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7841 u64 64),(R u1 Z3 1)⟩,⟨(R Z745 u16 16),Z4803,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1433 60),Z5494,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2365 109),Z6396,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z148,Z3672,Z148,Z148⟩,⟨(R Z1014 u24 24),Z5049,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u29 Z1564 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,⟨(R u88 Z1181 88),Z5204,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1848,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1848,Z1848⟩,⟨(R u103 Z2832 103),(R (R Z7076 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨Z1346,Z5343,Z1346,Z1346⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨(R u60 Z3067 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z4852 u106 106),Z883,Z883⟩,⟨(R Z1464 u124 124),Z5532,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2490 49),Z6496,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3799,Z184,Z184⟩,⟨(R u88 Z1032 88),(R Z5095 u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5692 u63 63) u106 106) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2667,Z6813,Z2667,Z2667⟩⟩,⟨⟨Z347,Z4194,Z347,Z347⟩,⟨(R u88 Z1237 88),Z5242,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z1948 u40 40),(R (R (R Z5849 u63 63) u106 106) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2881 88),(R (R Z7199 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z554,(R Z4526 u106 106),Z554,Z554⟩,⟨Z1368,Z5378,Z1368,Z1368⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6212,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3195,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z4894,Z933,Z933⟩,⟨(R u93 Z1492 93),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨Z1102,Z5133,Z1102,Z1102⟩,⟨Z1757,(R (R Z5724 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2748,(R (R Z6886 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1253 88),Z5283,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u103 Z2029 103),Z5964,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2947 60),(R Z7391 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4618 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1396,Z5413,Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3314 u127 127),(R Z7587 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,(R Z4972 u106 106),Z984,Z984⟩,⟨(R u29 Z1509 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,(R Z4022 u106 106),Z283,Z283⟩,⟨(R u88 Z1137 88),(R Z5176 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z1808 103),Z5759,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2777,(R (R Z6944 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z486,Z4350,Z486,Z486⟩,⟨Z1316,(R (R Z5312 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u104 Z2075 104),Z6022,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2999,(R (R Z7420 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4730 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),Z5459,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4811,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1442,Z5499,Z1442,Z1442⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1019,Z5067,Z1019,Z1019⟩,⟨(R u93 Z1581 93),Z5648,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z4146,Z329,Z329⟩,⟨Z1186,(R Z5215 u106 106),Z1186,Z1186⟩,⟨(R u104 Z1856 104),(R (R Z5806 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z536,Z4450,Z536,Z536⟩,⟨Z1350,(R (R Z5351 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R Z4861 u106 106),Z901,Z901⟩,⟨(R u29 Z1470 29),Z5542,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z6516,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨Z1039,Z5100,Z1039,Z1039⟩,⟨(R u88 Z1647 88),Z5700,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2676 u124 124),(R Z6838 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4210,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1241 88),Z5253,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u104 Z1962 104),(R (R Z5856 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 (R u88 Z2885 88) 104),Z7280,(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩,⟨⟨Z558,Z4546,Z558,Z558⟩,⟨Z1375,Z5385,Z1375,Z1375⟩,⟨(R u44 Z2255 44),Z6238,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3205,Z7490,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,(R (R Z4900 u63 63) u127 127),Z953,Z953⟩,⟨(R u93 Z1496 93),Z5577,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨(R Z1117 u24 24),Z5143,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1762 u106 106),(R Z5736 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2754,Z6907,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4300,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1266 29),(R Z5294 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5974,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z2962 60),(R (R Z7402 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,(R Z4666 u106 106),Z594,Z594⟩,⟨Z1404,Z5426,Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7626 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z4986,Z989,Z989⟩,⟨(R u93 Z1529 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),(R Z6708 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨Z1160,(R (R Z5182 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u44 Z1820 44),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2782,Z6962,Z2782,Z2782⟩⟩,⟨⟨Z497,(R (R Z4366 u63 63) u127 127),Z497,Z497⟩,⟨Z1323,Z5325,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4758,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1421,Z5471,Z1421,Z1421⟩,⟨(R u45 Z2333 45),Z6350,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z7740 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z4829,Z776,Z776⟩,⟨Z1450,(R (R Z5508 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6426,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z165,Z3762,Z165,Z165⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨(R u93 Z1593 93),(R Z5656 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4166,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1229 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1868 u108 108),(R (R Z5813 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2867,(R Z7166 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z543,Z4474,Z543,Z543⟩,⟨Z1354,Z5363,Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z6160,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z4871,Z908,Z908⟩,⟨(R u29 Z1483 29),(R Z5552 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),(R Z6532 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3825,Z193,Z193⟩,⟨(R u93 Z1070 93),Z5109,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5707 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2680 u124 124),Z6851,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4250 u63 63) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1245 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1969,Z5864,Z1969,Z1969⟩,⟨Z2916,(R (R Z7298 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z564,Z4582,Z564,Z564⟩,⟨Z1388,(R Z5399 u106 106),Z1388,Z1388⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6294 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3209,Z7519,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z88,Z88⟩,⟨Z959,Z4931,Z959,Z959⟩,⟨(R u29 Z1501 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R Z6600 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u88 Z1122 88),(R Z5158 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1787 u39 39),Z5743,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2758,(R (R Z6933 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨(R u93 Z1286 93),Z5299,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5988,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2979,(R (R Z7408 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4689 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1409,Z5438,Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z6335 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7704 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z5016,Z997,Z997⟩,⟨(R u93 Z1533 93),Z5623,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z4086,Z294,Z294⟩,⟨(R Z1169 u24 24),Z5188,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1827 44),(R (R Z5782 u63 63) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2787,(R (R Z7053 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u106 106),Z4382,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1333,(R Z5333 u106 106),Z1333,Z1333⟩,⟨(R u44 Z2152 44),Z6068,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7441 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z714,Z4769,Z714,Z714⟩,⟨Z1425,Z5476,Z1425,Z1425⟩,⟨(R u45 Z2337 45),Z6362,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3394,(R Z7767 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4837 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1460,(R Z5525 u106 106),Z1460,Z1460⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6444,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u88 Z1027 88),Z5084,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5671 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u60 Z2646 60),Z6800,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z343,Z4174,Z343,Z343⟩,⟨(R u88 Z1233 88),Z5230,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5843 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u104 (R u88 Z2876 88) 104),(R (R Z7191 u16 16) u80 80),(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩,⟨⟨Z547,Z4506,Z547,Z547⟩,⟨Z1358,(R (R Z5372 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u44 Z2244 44),Z6190,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3180 u64 64),(R (R Z7481 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R Z4884 u106 106),Z927,Z927⟩,⟨(R u93 Z1488 93),(R Z5566 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R Z5120 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6873 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4266,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 Z1249 88),(R (R Z5276 u63 63) u127 127),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5954,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2933 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4594 u106 106),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1392,(R (R Z5407 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u45 Z2300 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3310,Z7558,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R (R Z4951 u63 63) u127 127),Z970,Z970⟩,⟨(R u29 Z1505 29),Z5599,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),Z6666,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R u88 Z1132 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z1796 103),(R (R Z5749 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2771,(R (R Z6940 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z480,Z4334,Z480,Z480⟩,⟨Z1304,Z5305,Z1304,Z1304⟩,⟨(R u104 Z2069 104),Z6006,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7414 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4707 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1413,Z5450,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,(R Z7722 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R Z5037 u106 106),Z1004,Z1004⟩,⟨Z1553,(R Z5636 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2588 49),(R Z6763 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z4114,Z298,Z298⟩,⟨(R u88 Z1177 88),Z5198,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1834,(R Z5796 u106 106),Z1834,Z1834⟩,⟨(R Z2810 u39 39),(R (R Z7068 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z511 u106 106),Z4398,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1342,Z5338,Z1342,Z1342⟩,⟨(R u44 Z2198 44),Z6094,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7447 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4783 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5489 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),Z6378,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3412,(R Z7795 u64 64),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R Z7842 u64 64),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4804,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1434,Z5495,Z1434,Z1434⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z152,Z3679,Z152,Z152⟩,⟨(R Z1015 u24 24),(R (R Z5050 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1565 29),Z5643,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z4134,Z317,Z317⟩,⟨(R u88 Z1182 88),Z5206,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u104 Z1850 104),Z5802,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2835 u127 127),(R (R Z7077 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z524,Z4426,Z524,Z524⟩,⟨Z1347,(R Z5345 u106 106),Z1347,Z1347⟩,⟨Z2231,Z6116,Z2231,Z2231⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7456 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4854,Z894,Z894⟩,⟨(R Z1465 u124 124),(R Z5535 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2491 49),Z6500,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3801,Z185,Z185⟩,⟨(R u88 Z1033 88),Z5096,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1637 88),Z5693,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2670,(R Z6817 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z353,Z4198,Z353,Z353⟩,⟨(R u88 Z1238 88),Z5243,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u104 Z1954 104),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 (R u88 Z2882 88) 104),(R (R Z7200 u16 16) u80 80),(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩,⟨⟨Z555,Z4534,Z555,Z555⟩,⟨Z1369,Z5380,Z1369,Z1369⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6220,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3196,(R (R Z7486 u16 16) u80 80),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4896,Z934,Z934⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,Z6564,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1113,(R (R Z5137 u63 63) u127 127),Z1113,Z1113⟩,⟨(R Z1759 u106 106),(R Z5732 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2749,(R (R Z6902 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z4294,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5284 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5966,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z2949 60),(R (R Z7398 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4649 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1400,(R (R Z5414 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7596 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z4973,Z985,Z985⟩,⟨(R u29 Z1510 29),(R Z5610 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,⟨Z1140,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1140,Z1140⟩,⟨(R u103 Z1809 103),(R (R Z5760 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2778,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z488,Z4352,Z488,Z488⟩,⟨Z1318,Z5314,Z1318,Z1318⟩,⟨(R u104 Z2082 104),Z6024,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 Z3009 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4746,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R (R Z5463 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u45 Z2330 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R Z7732 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),(R (R Z4812 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1444,Z5501,Z1444,Z1444⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z162,Z3758,Z162,Z162⟩,⟨(R u88 Z1020 88),Z5068,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1582 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4150,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u104 Z1857 104),Z5807,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z539,Z4462,Z539,Z539⟩,⟨Z1351,Z5353,Z1351,Z1351⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7474 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,Z4863,Z904,Z904⟩,⟨(R u29 Z1473 29),Z5546,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6518,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3818,Z190,Z190⟩,⟨Z1042,(R (R Z5101 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u88 Z1650 88),(R (R Z5701 u63 63) u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2677,Z6843,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4214,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1242 88),(R (R Z5257 u63 63) u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u104 Z1963 104),Z5858,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 (R u88 Z2886 88) 104),(R Z7286 u64 64),(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩,⟨⟨Z559,(R (R Z4550 u63 63) u127 127),Z559,Z559⟩,⟨Z1380,(R (R Z5389 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6270,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3206,Z7495,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,(R (R Z4903 u63 63) u127 127),Z954,Z954⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),Z6588,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R Z1118 u24 24),(R (R Z5147 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1763 u106 106),(R (R (R Z5737 u63 63) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2755,Z6908,Z2755,Z2755⟩⟩,⟨⟨Z455,Z4306,Z455,Z455⟩,⟨(R u29 Z1267 29),(R Z5296 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5978,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2963,(R (R Z7405 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z599,(R (R (R Z4670 u63 63) u106 106) u127 127),Z599,Z599⟩,⟨Z1406,(R (R Z5430 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7691,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R (R Z4990 u63 63) u127 127),Z991,Z991⟩,⟨(R u93 Z1530 93),(R Z5618 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2558 113),Z6714,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,Z4070,Z291,Z291⟩,⟨Z1165,Z5183,Z1165,Z1165⟩,⟨Z1821,(R (R Z5778 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2783,Z6986,Z2783,Z2783⟩⟩,⟨⟨Z499,Z4370,Z499,Z499⟩,⟨Z1327,(R (R Z5326 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2133 u106 106),(R (R Z6044 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4759,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1422 60),(R (R Z5472 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z7756,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z830,(R Z4831 u106 106),Z830,Z830⟩,⟨Z1451,Z5515,Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z166,Z3763,Z166,Z166⟩,⟨Z1024,Z5074,Z1024,Z1024⟩,⟨(R Z1604 u127 127),Z5658,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2628,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z340,Z4169,Z340,Z340⟩,⟨(R u88 Z1230 88),Z5226,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u45 Z1879 45),(R (R Z5816 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u104 Z2869 104),(R (R Z7173 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z544,(R Z4486 u106 106),Z544,Z544⟩,⟨Z1355,(R Z5366 u106 106),Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,Z4872,Z920,Z920⟩,⟨(R u93 Z1484 93),Z5553,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6534,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4254,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1246 88),(R Z5270 u106 106),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1975,(R (R Z5865 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4586 u63 63) u127 127),Z565,Z565⟩,⟨Z1389,(R Z5401 u106 106),Z1389,Z1389⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6296 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3304,(R Z7521 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,Z4932,Z960,Z960⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R u88 Z1124 88),Z5159,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1788 u39 39),Z5745,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2759,(R (R Z6935 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨(R u93 Z1287 93),Z5301,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5990,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2990,(R (R Z7409 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4690 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,(R (R Z5442 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z7718,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R (R Z5020 u63 63) u127 127),Z998,Z998⟩,⟨(R u93 Z1534 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2579 49),(R Z6747 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,(R Z4094 u106 106),Z295,Z295⟩,⟨(R Z1170 u24 24),(R (R Z5189 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1828,Z5784,Z1828,Z1828⟩,⟨Z2791,Z7057,Z2791,Z2791⟩⟩,⟨⟨(R Z508 u106 106),Z4386,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1335,Z5334,Z1335,Z1335⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z715,Z4775,Z715,Z715⟩,⟨(R u60 Z1426 60),Z5479,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2338 45),Z6364,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,(R Z7768 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4844,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1461 u124 124),Z5526,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u104 Z2469 104),(R Z6446 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z176,Z3773,Z176,Z176⟩,⟨(R u88 Z1028 88),(R (R Z5087 u63 63) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5675,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2647,(R Z6805 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z344 103),Z4182,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1234 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1924,(R Z5845 u106 106),Z1924,Z1924⟩,⟨Z2877,(R (R Z7192 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z548,(R (R Z4510 u63 63) u127 127),Z548,Z548⟩,⟨Z1359,(R Z5375 u106 106),Z1359,Z1359⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6192,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R Z3181 u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z4887 u106 106),Z930,Z930⟩,⟨(R u93 Z1489 93),(R Z5567 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,Z5122,Z1091,Z1091⟩,⟨Z1723,(R (R Z5716 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4270,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 Z1250 88),(R Z5278 u106 106),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5956,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2934 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4602,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1393,Z5408,Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R (R Z6307 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7560 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R Z4959 u106 106),Z979,Z979⟩,⟨(R u29 Z1506 29),(R Z5601 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),Z6668,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R u88 Z1133 88),(R Z5172 u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z1798 103),(R (R Z5752 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2774,(R (R Z6941 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z482,(R Z4342 u106 106),Z482,Z482⟩,⟨Z1307,(R (R Z5306 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u104 Z2071 104),Z6008,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7417 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4708 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨Z1005,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1005,Z1005⟩,⟨(R u29 Z1554 29),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,(R (R Z4118 u63 63) u127 127),Z299,Z299⟩,⟨(R u88 Z1178 88),(R Z5201 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u44 Z1838 44),(R Z5797 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2816 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨Z1343,(R (R Z5339 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u44 Z2199 44),Z6102,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z3061 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4794,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1430,(R Z5490 u106 106),Z1430,Z1430⟩,⟨(R u109 Z2359 109),Z6384,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3413,(R Z7796 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7847 u64 64),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),Z4808,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1440,Z5497,Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R Z6399 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z158,Z3726,Z158,Z158⟩,⟨Z1017,Z5058,Z1017,Z1017⟩,⟨(R u29 Z1567 29),Z5645,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4138,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1183 88),(R (R Z5207 u63 63) u127 127),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u104 Z1851 104),Z5803,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2840,(R (R Z7078 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z529,Z4434,Z529,Z529⟩,⟨Z1348,Z5347,Z1348,Z1348⟩,⟨Z2232,Z6120,Z2232,Z2232⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7457 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z896,(R (R Z4858 u63 63) u127 127),Z896,Z896⟩,⟨(R u29 Z1468 29),Z5537,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z6510,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z187,Z3810,Z187,Z187⟩,⟨(R u88 Z1034 88),Z5097,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u88 Z1641 88),(R (R Z5697 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2673,Z6833,Z2673,Z2673⟩⟩,⟨⟨Z354,Z4202,Z354,Z354⟩,⟨(R u88 Z1239 88),Z5245,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1957,Z5853,Z1957,Z1957⟩,⟨(R u104 Z2883 104),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z556,Z4536,Z556,Z556⟩,⟨Z1370,(R (R Z5381 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u44 Z2253 44),Z6224,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3197,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4897 u63 63) u127 127),Z936,Z936⟩,⟨(R u93 Z1494 93),Z5573,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z250,Z3860,Z250,Z250⟩,⟨Z1114,Z5138,Z1114,Z1114⟩,⟨(R Z1760 u106 106),(R Z5733 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2750,Z6904,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z5292 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5970 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z2958 60),(R (R Z7400 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4654 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,(R (R Z5417 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3316 u124 124),Z7618,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,Z4974,Z986,Z986⟩,⟨(R u93 Z1527 93),Z5612,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,(R (R Z4046 u63 63) u127 127),Z287,Z287⟩,⟨Z1146,Z5178,Z1146,Z1146⟩,⟨Z1815,(R Z5769 u106 106),Z1815,Z1815⟩,⟨Z2780,Z6948,Z2780,Z2780⟩⟩,⟨⟨Z491,Z4354,Z491,Z491⟩,⟨Z1321,Z5322,Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z6026 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3041,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4751,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,Z5464,Z1419,Z1419⟩,⟨(R u45 Z2331 45),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4821,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1445,(R (R Z5502 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z163,Z3759,Z163,Z163⟩,⟨(R u88 Z1021 88),Z5071,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u93 Z1590 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z4154,Z331,Z331⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨Z1860,Z5809,Z1860,Z1860⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7104,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4466 u63 63) u127 127),Z541,Z541⟩,⟨Z1352,Z5358,Z1352,Z1352⟩,⟨(R Z2237 u108 108),Z6146,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7475 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R (R Z4867 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1474 29),Z5549,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),Z6524,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨(R u29 Z1044 29),Z5106,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),Z5703,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2678 u124 124),Z6845,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4226 u106 106),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1243 88),(R Z5261 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u104 Z1966 104),(R (R Z5859 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z560,Z4573,Z560,Z560⟩,⟨Z1381,(R Z5397 u106 106),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6284,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3207,(R Z7500 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z957,Z4916,Z957,Z957⟩,⟨(R u93 Z1498 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),Z6592,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3873,Z259,Z259⟩,⟨(R Z1119 u24 24),(R Z5150 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨Z2756,Z6911,Z2756,Z2756⟩⟩,⟨⟨Z459,Z4308,Z459,Z459⟩,⟨(R u29 Z1273 29),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5980,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2965,(R (R Z7406 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z605,(R (R (R Z4671 u63 63) u106 106) u127 127),Z605,Z605⟩,⟨Z1407,Z5434,Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R (R Z6333 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z7696 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z4997,Z992,Z992⟩,⟨(R u93 Z1531 93),Z5619,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R Z6716 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z292,Z4074,Z292,Z292⟩,⟨Z1166,Z5185,Z1166,Z1166⟩,⟨Z1822,Z5779,Z1822,Z1822⟩,⟨Z2784,Z6989,Z2784,Z2784⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨Z1329,Z5327,Z1329,Z1329⟩,⟨(R u44 Z2150 44),Z6052,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4763,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1423 60),(R Z5474 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2335 45),Z6358,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3392,(R Z7758 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4833,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1453,Z5516,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6432,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z167,Z3764,Z167,Z167⟩,⟨Z1025,(R Z5081 u106 106),Z1025,Z1025⟩,⟨Z1606,Z5663,Z1606,Z1606⟩,⟨(R u60 Z2637 60),Z6793,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4170,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1231 88),(R Z5228 u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5839 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u88 Z2873 88),(R Z7187 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨Z1356,Z5368,Z1356,Z1356⟩,⟨Z2241,Z6180,Z2241,Z2241⟩,⟨Z3158,(R (R Z7479 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,Z4874,Z923,Z923⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2705,(R Z6855 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4258,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1247 88),Z5272,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5868 u63 63) u127 127),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2927 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,(R (R Z4587 u63 63) u127 127),Z567,Z567⟩,⟨Z1390,(R (R (R Z5402 u63 63) u106 106) u127 127),Z1390,Z1390⟩,⟨(R u44 Z2264 44),(R (R Z6298 u16 16) u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3305,(R Z7530 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,Z4942,Z962,Z962⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),Z6658,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z265,Z3877,Z265,Z265⟩,⟨(R u88 Z1125 88),Z5160,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1789,(R (R Z5746 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2760,(R (R Z6936 u16 16) u80 80),Z2760,Z2760⟩⟩,⟨⟨Z475,Z4322,Z475,Z475⟩,⟨(R u93 Z1292 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5992,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4705 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7720,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z5024,Z999,Z999⟩,⟨(R u93 Z1535 93),(R Z5633 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2586 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,Z4104,Z296,Z296⟩,⟨(R Z1172 u24 24),(R (R Z5192 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z1832 44),(R (R Z5785 u63 63) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2794,Z7062,Z2794,Z2794⟩⟩,⟨⟨(R Z509 u106 106),(R Z4394 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1336,Z5335,Z1336,Z1336⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4777 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1427,(R (R Z5480 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2339 45),Z6366,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3397,Z7784,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4848 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1462 u124 124),Z5527,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u104 Z2475 104),(R Z6448 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨Z1029,Z5089,Z1029,Z1029⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5679 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u60 Z2648 60),Z6807,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4186 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1235 88),Z5238,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1943,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1943,Z1943⟩,⟨(R u88 Z2879 88),(R (R Z7196 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z550,Z4514,Z550,Z550⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨(R u44 Z2247 44),Z6200,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3182 u64 64),(R (R Z7483 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R (R (R Z4888 u63 63) u106 106) u127 127),Z931,Z931⟩,⟨(R u93 Z1490 93),(R Z5568 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5125,Z1095,Z1095⟩,⟨Z1735,(R Z5718 u106 106),Z1735,Z1735⟩,⟨Z2737,(R Z6880 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4274,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1251 88),Z5279,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5958,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2939 113),(R Z7352 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z579,Z4606,Z579,Z579⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨(R u45 Z2303 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7582,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4961,Z980,Z980⟩,⟨(R u29 Z1507 29),Z5603,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),(R Z6672 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3959,Z281,Z281⟩,⟨(R u88 Z1134 88),(R Z5173 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1799,(R Z5754 u106 106),Z1799,Z1799⟩,⟨Z2775,(R (R Z6942 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z483,Z4345,Z483,Z483⟩,⟨Z1309,Z5308,Z1309,Z1309⟩,⟨(R u104 Z2072 104),Z6018,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2997 u106 106),(R (R Z7418 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4714,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,(R (R Z5453 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7726 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z146,Z3649,Z146,Z146⟩,⟨Z1009,(R (R Z5046 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u29 Z1555 29),Z5638,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R Z6778 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R u88 Z1179 88),Z5202,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u104 Z1845 104),(R Z5798 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u103 Z2819 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z513,Z4406,Z513,Z513⟩,⟨Z1344,Z5340,Z1344,Z1344⟩,⟨Z2209,(R (R Z6110 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7451 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z722,(R (R Z4798 u63 63) u127 127),Z722,Z722⟩,⟨(R u60 Z1431 60),(R Z5492 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),Z6388,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,(R Z7836 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z7852 u64 64),(R u1 Z18 1)⟩,⟨Z750,Z4809,Z750,Z750⟩,⟨Z1441,(R (R Z5498 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R Z6400 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z159,Z3729,Z159,Z159⟩,⟨Z1018,(R Z5066 u106 106),Z1018,Z1018⟩,⟨(R u93 Z1580 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,⟨(R u88 Z1184 88),Z5213,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1854,Z5805,Z1854,Z1854⟩,⟨Z2841,(R (R Z7079 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z531,(R Z4442 u106 106),Z531,Z531⟩,⟨Z1349,Z5350,Z1349,Z1349⟩,⟨Z2234,Z6126,Z2234,Z2234⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨Z898,Z4859,Z898,Z898⟩,⟨(R u29 Z1469 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),Z6512,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3811,Z188,Z188⟩,⟨Z1035,Z5098,Z1035,Z1035⟩,⟨(R u88 Z1643 88),Z5698,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2675 u124 124),Z6834,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4206,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1240 88),(R (R Z5246 u63 63) u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u104 Z1961 104),Z5855,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u88 Z2884 88),(R Z7247 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z557,Z4538,Z557,Z557⟩,⟨Z1374,Z5384,Z1374,Z1374⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6226,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3202,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z4899,Z941,Z941⟩,⟨(R u93 Z1495 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨(R Z1116 u24 24),(R Z5141 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1761,(R Z5734 u106 106),Z1761,Z1761⟩,⟨Z2752,Z6906,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z4298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),(R Z5293 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5972 u16 16) u80 80),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u60 Z2959 60),(R (R Z7401 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z593,(R Z4656 u106 106),Z593,Z593⟩,⟨Z1403,Z5425,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R (R Z4978 u63 63) u127 127),Z988,Z988⟩,⟨(R u93 Z1528 93),Z5615,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z4050,Z288,Z288⟩,⟨Z1148,Z5179,Z1148,Z1148⟩,⟨Z1818,(R Z5772 u106 106),Z1818,Z1818⟩,⟨Z2781,Z6961,Z2781,Z2781⟩⟩,⟨⟨Z496,Z4362,Z496,Z496⟩,⟨Z1322,Z5323,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z6028 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,(R (R Z7434 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z671,Z4755,Z671,Z671⟩,⟨(R u60 Z1420 60),(R Z5466 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,Z7738,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R (R Z4825 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1447,(R (R Z5505 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2412 109),Z6416,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z164,Z3761,Z164,Z164⟩,⟨(R u88 Z1022 88),(R (R Z5072 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u93 Z1591 93),Z5653,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,(R Z4162 u106 106),Z334,Z334⟩,⟨(R u88 Z1228 88),Z5220,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z1863 104),(R (R Z5810 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7106 u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z542,Z4470,Z542,Z542⟩,⟨Z1353,(R (R Z5362 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z6158,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7476 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R Z4869 u106 106),Z907,Z907⟩,⟨(R u29 Z1477 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z6528,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3823,Z192,Z192⟩,⟨(R u29 Z1057 29),(R Z5108 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5704 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2679 u124 124),(R Z6847 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z380,Z4230,Z380,Z380⟩,⟨(R u88 Z1244 88),Z5263,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1968,(R (R Z5862 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u49 Z2902 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z562,Z4574,Z562,Z562⟩,⟨Z1383,(R Z5398 u106 106),Z1383,Z1383⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6286,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3208,Z7516,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R Z4930 u106 106),Z958,Z958⟩,⟨(R u93 Z1499 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R Z1121 u24 24),(R (R Z5156 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1786 u39 39),(R (R Z5742 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2757,(R (R Z6932 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z462,(R (R Z4310 u63 63) u127 127),Z462,Z462⟩,⟨(R u93 Z1281 93),Z5298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5986,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2971,(R (R Z7407 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,Z5437,Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z7699,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5007,Z993,Z993⟩,⟨(R u93 Z1532 93),Z5620,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),Z6732,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,⟨Z1167,(R (R Z5186 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u44 Z1826 44),Z5781,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2786,(R Z7035 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z506,Z4378,Z506,Z506⟩,⟨Z1330,Z5330,Z1330,Z1330⟩,⟨(R u44 Z2151 44),Z6058,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3049 u124 124),(R (R Z7440 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4767 u63 63) u127 127),Z696,Z696⟩,⟨Z1424,Z5475,Z1424,Z1424⟩,⟨(R u45 Z2336 45),Z6360,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3393,(R Z7765 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4836,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1456,(R (R Z5520 u63 63) u127 127),Z1456,Z1456⟩,⟨Z2435,Z6440,Z2435,Z2435⟩⟩,⟨⟨Z172,Z3765,Z172,Z172⟩,⟨(R u88 Z1026 88),Z5083,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5666,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u60 Z2645 60),Z6795,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4171,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1232 88),Z5229,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u88 Z2875 88),(R (R Z7188 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z546,Z4498,Z546,Z546⟩,⟨Z1357,Z5369,Z1357,Z1357⟩,⟨(R u44 Z2243 44),Z6184,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3179 u64 64),(R (R Z7480 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4875 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1486 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z6869,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4262,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1248 88),Z5275,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5871 u63 63) u127 127),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2928 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,(R (R Z4588 u63 63) u127 127),Z568,Z568⟩,⟨Z1391,Z5403,Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3306,(R Z7556 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z4947,Z967,Z967⟩,⟨(R u29 Z1504 29),Z5598,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1131,Z5163,Z1131,Z1131⟩,⟨(R Z1791 u39 39),Z5748,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2769,(R (R Z6937 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5303,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2068 104),Z5996,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2994 u124 124),(R (R Z7412 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4706 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,Z7721,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,(R Z5036 u106 106),Z1003,Z1003⟩,⟨(R u93 Z1536 93),(R Z5634 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2587 49),Z6761,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z297,Z4106,Z297,Z297⟩,⟨(R u88 Z1175 88),Z5195,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z1833 44),(R (R Z5788 u63 63) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7067 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4397,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1341,Z5336,Z1341,Z1341⟩,⟨(R u44 Z2197 44),Z6092,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3056 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4780,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5488 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),Z6368,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,(R Z7786 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4849,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1463 u124 124),(R (R Z5531 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6494,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z1030,Z5093,Z1030,Z1030⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5688 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z346 103),Z4190,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1236 88),(R Z5240 u106 106),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z1945 u40 40),(R Z5848 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2880 104),(R (R Z7197 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z551,Z4518,Z551,Z551⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6210,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3183,(R (R Z7484 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z4893 u63 63) u127 127),Z932,Z932⟩,⟨(R u93 Z1491 93),(R Z5570 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3841,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,(R (R Z5126 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1736,Z5720,Z1736,Z1736⟩,⟨Z2744,(R Z6882 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z408 1),Z4278,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1252 88),Z5280,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5962,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2946,(R Z7369 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u44 Z580 44),Z4614,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1395,(R (R Z5411 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2304 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7583,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z983,(R (R Z4965 u63 63) u127 127),Z983,Z983⟩,⟨(R u29 Z1508 29),Z5606,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4016,Z282,Z282⟩,⟨(R u88 Z1135 88),(R Z5174 u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1800,Z5757,Z1800,Z1800⟩,⟨Z2776,(R (R Z6943 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z485,Z4346,Z485,Z485⟩,⟨Z1315,(R (R Z5309 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u104 Z2074 104),Z6020,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7419 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4718 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,(R Z5457 u106 106),Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7730,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z147,Z3651,Z147,Z147⟩,⟨(R Z1011 u24 24),Z5047,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u29 Z1556 29),Z5639,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,⟨(R u88 Z1180 88),Z5203,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1847,(R Z5800 u106 106),Z1847,Z1847⟩,⟨(R u103 Z2829 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z517,(R (R Z4418 u63 63) u127 127),Z517,Z517⟩,⟨Z1345,Z5341,Z1345,Z1345⟩,⟨Z2229,(R (R Z6112 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z724,Z4800,Z724,Z724⟩,⟨(R u60 Z1432 60),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2364 109),Z6392,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3422,Z7840,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29554 ok29554)
