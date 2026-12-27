import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s32051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1153011674090078222) (lf 57349)) (node (lf 4228112407) (lf 13691543628) (lf 8781713142954398154832) (lf 4228112407)) (node (lf 57730333745223) (lf 900819985864507432) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214430691536) (lf 1130537656821645332) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1122313) (lf 3244397) (lf 7305649325995941199894) (lf 1122313)) (node (lf 59926403915789) (lf 963853888912736280) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 12080021550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 1130533262130511942) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 900809546141335580) (lf 9076734923155465437220) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 85766202294300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 8265096208204882935862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896983) (lf 8559955857719852957704) (lf 7986896983) (lf 7986896983))) (node (node (lf 118208171532423) (lf 98966985670702) (lf 9002983986652628320312) (lf 118208171532423)) (node (lf 8389107757) (lf 918821190502826014) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 138553498501216) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 1153051256106614792) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1153030365788028942) (lf 1335435)) (node (lf 6510092317) (lf 14228414548) (lf 9076861061328427384936) (lf 6510092317)) (node (lf 110514274869385) (lf 1008916274136809512) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1130512369127571492) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3416479) (lf 8707800033984021921814) (lf 1138699)) (node (lf 12282388627) (lf 954846689523925016) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292552) (lf 963882476215304238) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 61030076637231) (lf 1130531064315183192) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 29139004465157) (lf 107212987269150) (lf 9076870031144286797860) (lf 29139004465157)) (node (lf 3825655833) (lf 8264961085922410414108) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 13690830912) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852466233) (lf 8560027915313891016712) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893719) (lf 1008905283517022260) (lf 7969930296323065118788) (lf 5972893719)) (node (lf 1441187619047702584) (lf 7822239229252087496734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 7305649320498383061004) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 98967120789636) (lf 702645107438092312) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560262138234951729288) (lf 1008923970718318632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 810731500307120152) (lf 9002758795676143108132) (lf 13758472331)) (node (lf 103916265447573) (lf 7896161310237346398232) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1130538762238869612) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235077) (lf 1008893184392585246) (lf 9002947947960004640806) (lf 117108257235077)) (node (lf 12416630936) (lf 9298077833243826683932) (lf 12416630936) (lf 12416630936)) (node (lf 6510288983) (lf 918844280381472840) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 8707691939896383438856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280507017) (lf 10939383872) (lf 9076861041537218084932) (lf 119307280507017)) (node (lf 117111747322053) (lf 7822338308443889827870) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305037) (lf 1130522263121756172) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 8707691942095406694412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 9076626827968315326484) (lf 1543626759)) (node (lf 1035927981061849222) (lf 810731499300388888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 123151745286188) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 891820486613844036) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 1008913529116033048) (lf 8560172045895129923620) (lf 10671480971)) (node (lf 30239992635415) (lf 7895918118056491204636) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 117659824472116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 9076428662987640897544) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 10939121708) (lf 8560172056890246201400) (lf 84022336846697872777953286)) (node (lf 1564843) (lf 819741997224230942) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 9298113888429124780108) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 1153030365385375752) (lf 3260675) (lf 3260675))) (node (node (lf 1269907) (lf 109962102161480) (lf 9003056051943247773766) (lf 1269907)) (node (lf 98531217821735768159698950) (lf 98959536521256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321431) (lf 1130531059349127182) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 1153051256375050252) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8707610878401625505806) (lf 286739)) (node (lf 999886538786652302) (lf 123156241842254) (lf 1153052360450097232) (lf 999886538786652302)) (node (lf 57729796874309) (lf 12214255656) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 1130511268676403222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143286557491204) (lf 3342703) (lf 8707601875600417259542) (lf 9740205143286557491204)) (node (lf 90673421238057828838834188) (lf 810731500105793560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806791) (lf 963870381587218478) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 140750777180230) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 89620667285532) (lf 8781623046772594769956) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 819740897712652316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 123157516910646) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 6789077433839769534472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7895918115861830975622) (lf 123156241842222) (lf 9003056044246666379320) (lf 7895918115861830975622)) (node (lf 16980091037) (lf 1134993975837835294) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 1130484879457419272) (lf 1007699) (lf 1007699)) (node (lf 3162383) (lf 6051171644292049518604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 9002947934765865107470) (lf 7158066364012550996100)) (node (lf 1297089473536032792) (lf 14362001475) (lf 9076870070726705397868) (lf 1297089473536032792)) (node (lf 128107668906183) (lf 954875276826345512) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1130522264732368932) (lf 1876069) (lf 1876069))) (node (node (lf 80396297311661228071944203) (lf 3539325) (lf 9003056025554968707094) (lf 80396297311661228071944203)) (node (lf 64324987412517) (lf 7527172385566955733016) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791076936) (lf 117653516173358) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040935654) (lf 1108004263844298840) (lf 16040935654) (lf 16040935654))) (node (node (lf 83418980732527781374738436) (lf 89620801388574) (lf 8560118003799113007142) (lf 83418980732527781374738436)) (node (lf 31339638497305) (lf 85767141982236) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571270) (lf 138546787237952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 6789149491433807593480) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410069) (lf 12080144436) (lf 9076734940747651481668) (lf 3825410069)) (node (lf 614467) (lf 900806791725056030) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 8707601870102859120652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8559964871516177481748) (lf 10000375941)) (node (lf 1026919682161262724) (lf 7895909108658213191704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302231115) (lf 4295344172) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 1130511270958104632) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758603405) (lf 107212584779800) (lf 7305739405685070168100) (lf 13758603405)) (node (lf 134702591025301) (lf 9298122867041077215256) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1008905279020466228) (lf 14430134419) (lf 14430134419)) (node (lf 1908945) (lf 140754334629998) (lf 1908945) (lf 1908945))) (node (node (lf 117110136348821) (lf 1135014319085289502) (lf 1153040263003439142) (lf 117110136348821)) (node (lf 516123) (lf 10469621788) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 963880277192065096) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 7305793433487435923464) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007061) (lf 123156241842240) (lf 1153056757691367492) (lf 119309428007061)) (node (lf 117111747289221) (lf 963857187447881758) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 1153029266142167052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 1153029266679037972) (lf 4764917767)) (node (lf 31338833174537) (lf 918817891967893528) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 13422362668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171597) (lf 10201096216) (lf 7969885242734605287460) (lf 1171597)) (node (lf 93696104730989123407855638) (lf 85764994301980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 100060793143350) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 6789041405042750504968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421443301523) (lf 4496818220) (lf 7674737348549831868472) (lf 87421443301523)) (node (lf 2056363) (lf 86866653413406) (lf 2056363) (lf 2056363)) (node (lf 123709622493385) (lf 138552156323916) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 9002947931467330224136) (lf 3449251) (lf 3449251))) (node (node (lf 4093878285) (lf 13422362691) (lf 1153052359779008582) (lf 4093878285)) (node (lf 963880284776317062) (lf 123151745122344) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 1130537656418992142) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 6051207674188580175886) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7305739393590442262542) (lf 1204357)) (node (lf 2080612377) (lf 639043) (lf 9003056061838852423768) (lf 2080612377)) (node (lf 57729259970569) (lf 117653516058664) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 1130534358420930582) (lf 1876163) (lf 1876163))) (node (node (lf 9740205152083657170948) (lf 3408249) (lf 7305658333195195957270) (lf 9740205152083657170948)) (node (lf 11142112669538808283150) (lf 98966247473176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197523471) (lf 5235015726) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 1130533262801600592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 8707908128071660404772) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1134992876326207516) (lf 31339772813353) (lf 31339772813353)) (node (lf 47834326425623) (lf 963880277192015936) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913385) (lf 8559964864919107715080) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 9076897063737167347768) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 7527082316872943042590) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 9002983963562884136974) (lf 2483101701)) (node (lf 1351843) (lf 15033172003) (lf 1153055660998295662) (lf 1351843)) (node (lf 128107668906181) (lf 116553870327848) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 140754334023716) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 878287699444989976) (lf 9076897045045469675542) (lf 13624270987)) (node (lf 64324987297813) (lf 109961363914776) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 14227767342) (lf 14027432137) (lf 14027432137)) (node (lf 17248936169) (lf 1130533264412213352) (lf 17248936169) (lf 17248936169))) (node (node (lf 117108257235091) (lf 918841536971112478) (lf 1153022670817132582) (lf 117108257235091)) (node (lf 4362543145) (lf 10469507100) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061472918) (lf 1135023662652096576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 12215148598) (lf 9002983993249698086980) (lf 3825410057)) (node (lf 1663171) (lf 963857187447767070) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 1130481581190922252) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 1153011673955860492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7231862348601457147924) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 6641539518842936737816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 954862082686615596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 918841536568459288) (lf 8707691955289546227748) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 711654505716105244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 900818886755680308) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 140753998143606) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 98966985670696) (lf 8781713119864653971494) (lf 7822230218758660702340)) (node (lf 352283) (lf 9298122869240100470812) (lf 352283) (lf 352283)) (node (lf 48933972287513) (lf 9298113886230101524552) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513899808129212) (lf 8707745983091911983112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878684850667668) (lf 138546787147840) (lf 9002947965552190685254) (lf 972878684850667668)) (node (lf 8412670170696942895236) (lf 7896161313535881281566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353181) (lf 738668412469018638) (lf 16980353181) (lf 16980353181)) (node (lf 3375405) (lf 8560226075896518934540) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 9076734914359372414996) (lf 11208302727)) (node (lf 57728185999397) (lf 1008889885857480728) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301381) (lf 639020) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 1712271) (lf 89620666974236) (lf 9002902910864219226148) (lf 1712271)) (node (lf 105015777091751) (lf 900805692213231644) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 900819986267308086) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 5534689829625983565832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 10939383852) (lf 8560226100085774745656) (lf 100615985504407)) (node (lf 4362575925) (lf 10603528222) (lf 4362575925) (lf 4362575925)) (node (lf 8265118743802991411352) (lf 16912449614) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178761) (lf 8707836055084459556872) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 954875276826345507) (lf 8707836094666878156880) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 98960341893160) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 1130504671472320532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408183) (lf 7305649321597894688782) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7674737325460087685134) (lf 1204359)) (node (lf 6509813785) (lf 1008922877850550356) (lf 9076897081329353392216) (lf 6509813785)) (node (lf 57730333745161) (lf 918844280247222312) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892547) (lf 1130504672546062372) (lf 1892547) (lf 1892547))) (node (node (lf 13490004101) (lf 3187075) (lf 7674728322658879438870) (lf 13490004101)) (node (lf 3691421747) (lf 8264961083723387158552) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 524334) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 1130537660848177232) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801122323) (lf 10940022812) (lf 1153049058962374692) (lf 46732801122323)) (node (lf 35737953558553) (lf 7527082315773431414812) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 954875276826345536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815033) (lf 6125057697579801018376) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301653) (lf 98966985883700) (lf 7969885260326791331908) (lf 31337759301653)) (node (lf 4228243487) (lf 9297969747952281223198) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 7674521151578461880332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 963886874261880872) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 1130517866820010022) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 89620398571544) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 954846689524039704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 1135030259721961518) (lf 15101206729) (lf 15101206729)) (node (lf 1958097) (lf 140754334580840) (lf 1958097) (lf 1958097))) (node (node (lf 86321931657349) (lf 954852741804097566) (lf 1153030367398641702) (lf 86321931657349)) (node (lf 101717040857240) (lf 109961632350236) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106603593) (lf 14362001472) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 7231952413996934955016) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 112155286831139) (lf 9003056050843736145988) (lf 84122774184073)) (node (lf 97926681115943860034904130) (lf 900806792127774750) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369933) (lf 1130511268005314572) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 1153012773467504652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 8560027921910960783380) (lf 1006706695)) (node (lf 100066766635142) (lf 711652309242986520) (lf 100066766635142) (lf 100066766635142)) (node (lf 59928820162629) (lf 12214255660) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1130537659237564472) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448981879698046982) (lf 954870333587488792) (lf 1153022670682914852) (lf 9961448981879698046982)) (node (lf 1499191) (lf 711654507326717980) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 112162266251316) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566579) (lf 6789032397843495747592) (lf 8389566579) (lf 8389566579))) (node (node (lf 47830836387863) (lf 109964249595944) (lf 9076897053841562697766) (lf 47830836387863)) (node (lf 1548459) (lf 138548935098396) (lf 1548459) (lf 1548459)) (node (lf 5973286937) (lf 138551887888456) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 7969885227341442498568) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 1597504) (lf 8781623065464292442182) (lf 253979)) (node (lf 98531217821735768226848834) (lf 117658348077086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338079) (lf 1130511268139532302) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 8707836057283482812428) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 1153056754470141972) (lf 13355835527)) (node (lf 10920940896786378424328) (lf 963853888912719896) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8707854109071898132676) (lf 1135030259721961516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 936857584546742342) (lf 1908841) (lf 1908841))) (node (node (lf 1712265) (lf 810737553593761820) (lf 8560226089090658467876) (lf 1712265)) (node (lf 135802102669463) (lf 963856087935942684) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 8265060179407863906358) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513849524) (lf 7231790284410349322248) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 123158389325868) (lf 9076734934150581715000) (lf 118209782161559)) (node (lf 4094074925) (lf 1008893184392396830) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627771322520) (lf 138552693194836) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 9076842994153359736840) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 1008918473160097859) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 40136939708425) (lf 963869282075574312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 1130522263658627092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 8707601871202370748430) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 6789149494732342476814) (lf 90117)) (node (lf 86441664369572064459407374) (lf 13690830915) (lf 9003074071839315427408) (lf 86441664369572064459407374)) (node (lf 48933166964745) (lf 918834384642424872) (lf 48933166964745) (lf 48933166964745)) (node (lf 843877) (lf 140747891441684) (lf 843877) (lf 843877))) (node (node (lf 40133852209159) (lf 3309933) (lf 7674584207470803320854) (lf 40133852209159)) (node (lf 11068316684945203691532) (lf 1008889885857529880) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 100059853537326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108541542600) (lf 1130534361642156102) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 900827138327379996) (lf 1153035864822644772) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1008892084880769052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 116560447045686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 10939269166) (lf 9076770962947600744504) (lf 118209782210711)) (node (lf 8389107741) (lf 86866653462558) (lf 8389107741) (lf 8389107741)) (node (lf 778323) (lf 138005084799003) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 1153052355618258952) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7969930266636251168782) (lf 1597579)) (node (lf 6510092313) (lf 14227767363) (lf 9076897090125446414440) (lf 6510092313)) (node (lf 119311039013063) (lf 1135017065582231592) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 936838887815544859) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3441021) (lf 9002947939163911618582) (lf 1006739467)) (node (lf 1482805) (lf 963853888912883736) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 1008918473160097838) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 61029808201775) (lf 1130533263338471512) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 46732801187861) (lf 89620801241118) (lf 1153052357497307172) (lf 46732801187861)) (node (lf 35737953542185) (lf 9297978754052024352796) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 116553870327872) (lf 119311441649815) (lf 119311441649815)) (node (lf 7047159865) (lf 8707601867903835865096) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 8560226106682844512324) (lf 31337759301641)) (node (lf 1597507) (lf 7896026205547059920926) (lf 1597507) (lf 1597507)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 7674584201973245181964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 6789077440436839301140) (lf 10000343173)) (node (lf 125356406513826) (lf 702645109048705048) (lf 125356406513826) (lf 125356406513826)) (node (lf 8560262142083443769480) (lf 14362001448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 819744752580083736) (lf 9076545771971115532324) (lf 112710479093899)) (node (lf 134702859493557) (lf 9298113859841822457880) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 100067638165556) (lf 5839167571) (lf 5839167571)) (node (lf 1941713) (lf 140754334613612) (lf 1941713) (lf 1941713))) (node (node (lf 117110136316053) (lf 1008913529518686238) (lf 1153035864956862502) (lf 117110136316053)) (node (lf 12416614552) (lf 112160655638556) (lf 12416614552) (lf 12416614552)) (node (lf 53332287348761) (lf 8265060189303468556360) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675216444) (lf 8781478916191355863048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007063) (lf 13086867520) (lf 1153051260133146692) (lf 119309428007063)) (node (lf 112713432342661) (lf 8265060166213724373022) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980386013) (lf 1130531059214909452) (lf 16980386013) (lf 16980386013)) (node (lf 3227943) (lf 9076626823570268815372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 7305793440084505690132) (lf 2617368583)) (node (lf 31338833174565) (lf 819738698689347608) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 138546787123244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 1130512371275055172) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 1134996726496591896) (lf 9002893903664964468772) (lf 10671480967)) (node (lf 34638307581975) (lf 8264852999531353325596) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 123157382692916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 1152998479547695112) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 98966985670700) (lf 8707746009480191049784) (lf 84023517438318590189256710)) (node (lf 2056383) (lf 86865713889310) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 116561923440716) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 7969930263337716285448) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 109964249645128) (lf 9076843028238220197958) (lf 1269899)) (node (lf 127008023060679) (lf 4295327784) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321375) (lf 1130533258372415502) (lf 15101321375) (lf 15101321375)) (node (lf 3522863) (lf 1153052355886694412) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8781397854696597929998) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 123151745400899) (lf 1153055658985029712) (lf 999903581552459926)) (node (lf 44535120437257) (lf 112155286831144) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 8781388851895389683734) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7379508360984463310872) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1008906378532012078) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 140754334302278) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 107212853329948) (lf 9002983975657512042532) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 85766202310684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 138550679928886) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 7305586267904576503816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 123151745310766) (lf 9076843020541638803512) (lf 7896026205551489900690)) (node (lf 138551150149788) (lf 10603577374) (lf 138551150149788) (lf 138551150149788)) (node (lf 679963) (lf 1130485978969063432) (lf 679963) (lf 679963)) (node (lf 3211535) (lf 7674485122781442850828) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1153035863346249742) (lf 1089541)) (node (lf 1335331) (lf 14362894422) (lf 1153052362329145452) (lf 1335331)) (node (lf 119310502125705) (lf 1008918473160097832) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 1130531060825522212) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3383707) (lf 9003074039953478221846) (lf 9597722763)) (node (lf 31339638464533) (lf 900803493592891416) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791060552) (lf 639022) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040960233) (lf 1130538760896692312) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980840614172431630340) (lf 107212987432990) (lf 8707691956389057855526) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 954848888547180572) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 639040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872483031964266987576) (lf 7305658325498614562824) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 5972893717) (lf 13087703092) (lf 1153035866970128452) (lf 5972893717)) (node (lf 680003) (lf 918821190502973470) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 1130538755527983112) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 8781388846397831544844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 8707538824106122330132) (lf 11074117765)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 123151745138732) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 900803493190197272) (lf 7674674287159932289060) (lf 112710479093893)) (node (lf 134702322458773) (lf 117657945423896) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 1135006070465888308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105553) (lf 1130538762775740532) (lf 2105553) (lf 2105553))) (node (node (lf 6641530511650192507012) (lf 10940039198) (lf 8707908129171172032550) (lf 6641530511650192507012)) (node (lf 1007679) (lf 9298113862040845713436) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 1008916274136858696) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 7674728314962298044424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007049) (lf 123151745310784) (lf 7969930297422576746566) (lf 119309428007049)) (node (lf 8412670172896167502018) (lf 1008893184392675358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832803997) (lf 1107962482402443276) (lf 14832803997) (lf 14832803997)) (node (lf 3375401) (lf 7674737324360576057356) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 7674737328758622568468) (lf 4765048839)) (node (lf 57728185999399) (lf 83568118530072) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082885) (lf 112155421147180) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 1130531062973005892) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026924173) (lf 13087473688) (lf 8560181053094384680996) (lf 14026924173)) (node (lf 93696104703966975552176150) (lf 810733698323644444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 954863182198341686) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 8559928836122088685576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 13086752812) (lf 8781541992974418231352) (lf 100615582834835)) (node (lf 2056347) (lf 954849988058611742) (lf 2056347) (lf 2056347)) (node (lf 123709622493337) (lf 14227767374) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 9076734907762302648328) (lf 3482023) (lf 3482023))) (node (node (lf 6241361933) (lf 13423370312) (lf 1153055658313941062) (lf 6241361933)) (node (lf 1035937878814244998) (lf 360488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510288977) (lf 140754333843470) (lf 6510288977) (lf 6510288977)) (node (lf 3506485) (lf 6125057700878335901710) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8560117990604973473806) (lf 1335429)) (node (lf 4362330141) (lf 1597518) (lf 9076843038133824847960) (lf 4362330141)) (node (lf 57730333810761) (lf 123151745286184) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876131) (lf 140754333909014) (lf 1876131) (lf 1876131))) (node (node (lf 10268778631) (lf 3424633) (lf 8560036930209727168534) (lf 10268778631)) (node (lf 11142328850567594852390) (lf 819738699360550936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929465414) (lf 116553870213166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 1130534362313244752) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 8781695104366632828964) (lf 1220629)) (node (lf 31339772813337) (lf 10469359644) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641372183) (lf 1135017065582231616) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913369) (lf 8707538817509052563464) (lf 7986913369) (lf 7986913369))) (node (node (lf 1253401) (lf 98966985769012) (lf 1153055657374416952) (lf 1253401)) (node (lf 4362592287) (lf 810734799580200990) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 882790748243132424) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 9076464693983683182604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 8707908115977032499214) (lf 4630585349)) (node (lf 1368227) (lf 15033720928) (lf 1153056760912593012) (lf 1368227)) (node (lf 119310502109321) (lf 117653516173352) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 1130504672680280102) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 734173610880778264) (lf 6789149506826970382372) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 7822338305145354944536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 1008923970718318638) (lf 15101206733) (lf 15101206733)) (node (lf 1958121) (lf 1130534363923857512) (lf 1958121) (lf 1958121))) (node (node (lf 99516339626131) (lf 89620801503262) (lf 7674728331454972461094) (lf 99516339626131)) (node (lf 4362543129) (lf 7527172387765978988572) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 14227767360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8707610875103090622472) (lf 1024123) (lf 1024123))) (node (node (lf 5972893705) (lf 12214362166) (lf 9076770969544670511172) (lf 5972893705)) (node (lf 1728707) (lf 1008893184392560670) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1130484879725854732) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 7231871351402665394188) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 711652308303462424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1135006070465789996) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 1130533261190987832) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789794827) (lf 107212584894488) (lf 8781478931584518651940) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 711654505984540700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 7822320306140008218676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 140754334695542) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 100066497314856) (lf 9076861025044543668262) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 117658213859356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973385241) (lf 116561655005256) (lf 5973385241) (lf 5973385241)) (node (lf 9335178535360133824700) (lf 9002893888271801679880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667656) (lf 138551552344128) (lf 9076734941847163109446) (lf 972878684850667656)) (node (lf 8412670172895966150788) (lf 9298113863140357341214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 1130494775464869902) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8781587004781436207116) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 1153035863748902932) (lf 13355786375)) (node (lf 57727112224777) (lf 10200875032) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 963886874261880876) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155209) (lf 89620667007004) (lf 9076689887159191650340) (lf 1155209)) (node (lf 135802505339063) (lf 918820090991149084) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 7896107283534492270646) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705544077493) (lf 6051198663690790535176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 116553870237740) (lf 8707800052675719594040) (lf 118208171548823)) (node (lf 4362575917) (lf 810734797835304990) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638552) (lf 9298122900026426048596) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 1153040260990173192) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 954875276826345539) (lf 9002983999846767853648) (lf 846763051944411276)) (node (lf 44535120453701) (lf 900818886352863272) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474265) (lf 1130511268542185492) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506487) (lf 7674584203072756809742) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7969885230639977381902) (lf 1335431)) (node (lf 6510092319) (lf 1135023665269669972) (lf 1153055659521900632) (lf 6510092319)) (node (lf 114912455614661) (lf 109956397858856) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 891802890870751259) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3219847) (lf 9076680872263355498518) (lf 110511187370117)) (node (lf 7717953587) (lf 100065759117336) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412365) (lf 13422362670) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 1107999865797787728) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004497941) (lf 10469531676) (lf 8781713118765142343716) (lf 29139004497941)) (node (lf 4362543159) (lf 8264952078723155656732) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 963882476215304256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 6789140484234552836104) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346069) (lf 954862087988478004) (lf 8560181070686570725444) (lf 48929945346069)) (node (lf 12819292319) (lf 98966650126366) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 6125057699778824273932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 1153051256509267982) (lf 2483200005)) (node (lf 29140078370853) (lf 16912449603) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1008922871206674472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 1130522264866586662) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 83567380365336) (lf 7969741127546529169444) (lf 9887797112474035109892)) (node (lf 101716973740197) (lf 963853888912998424) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 15033172014) (lf 15101206729) (lf 15101206729)) (node (lf 17248919785) (lf 1130534364192292972) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516339658901) (lf 954849988058832926) (lf 8560226090190170095654) (lf 99516339658901)) (node (lf 12416630964) (lf 918820091125661724) (lf 12416630964) (lf 12416630964)) (node (lf 5973401685) (lf 1135030259721961536) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 7674674271766769500168) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 112161125400640) (lf 9076843027138708570180) (lf 101715094462613)) (node (lf 97926090784102505085681668) (lf 8265042151815214858270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 1130512367516958732) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 7231952416195958210572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 7674674278363839266836) (lf 1543577607)) (node (lf 126456052375714) (lf 7895918115857467949080) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 112155286831148) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067773902854) (lf 963853888912908312) (lf 7305793448880598712356) (lf 9961593097067773902854)) (node (lf 31339772698647) (lf 7379409283991684235292) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 12080234548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 7305541231908302716936) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447000599) (lf 112163272884264) (lf 1153056755678101542) (lf 47832447000599)) (node (lf 1548443) (lf 86864371712030) (lf 1548443) (lf 1548443)) (node (lf 103971162662587912732344344) (lf 1008918473160114252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3187075) (lf 8560181037701221892104) (lf 3187075) (lf 3187075))) (node (node (lf 221195) (lf 918844280247222307) (lf 9002983994349209714758) (lf 221195)) (node (lf 98530627489893313900199942) (lf 9298167906335885885470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 3359023) (lf 9076842996352382992396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 6125057705276382412822) (lf 11208417415)) (node (lf 3154485291) (lf 10200907800) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 15033172012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047258153) (lf 1130517868967493702) (lf 7047258153) (lf 7047258153))) (node (node (lf 114358739894408) (lf 89620667170844) (lf 8707800041680603316260) (lf 114358739894408)) (node (lf 100617327796375) (lf 1008892084880736284) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 112162400469046) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 7305577260705321746440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 138549404860460) (lf 1153035866164822072) (lf 100615985488019)) (node (lf 4094074909) (lf 1134993975837818910) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 9298167937122211463254) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 1153049057083326472) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 1008918479804039244) (lf 9003056057440805912656) (lf 8117414155484147122316)) (node (lf 48933703852103) (lf 1135006070465789992) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942040) (lf 1130531059751780372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 8781388847497343172622) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7674593210272011567118) (lf 155653)) (node (lf 105014031999119) (lf 13691805772) (lf 9076861048134287851600) (lf 105014031999119)) (node (lf 57729259986953) (lf 963870381587218472) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 140754333892628) (lf 827427) (lf 827427))) (node (node (lf 40134926082057) (lf 3162479) (lf 7969732112650693017622) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 10200924184) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523139655) (lf 918834384642424878) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 918823944650850332) (lf 8560262117887677497380) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 1134992876326191132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 9298122883533751631926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 1153002877594271752) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782145159) (lf 109962102112302) (lf 8707908139066776682552) (lf 118209782145159)) (node (lf 12685058205) (lf 954849988058660894) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 3260685) (lf 9076897037348888281096) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3375437) (lf 8560226076996030562318) (lf 1335443)) (node (lf 1297071879068287000) (lf 14228676692) (lf 1153055660595642472) (lf 1297071879068287000)) (node (lf 128107132035271) (lf 13422362664) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 936838892849070116) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3473789) (lf 9002983967960930648086) (lf 2885787659)) (node (lf 31339638579221) (lf 1008889885857677336) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513254010252525640) (lf 1135019264605519918) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13503516619794991923246) (lf 1130534362850115672) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 810737553727979550) (lf 1153055656032239652) (lf 46732801122309)) (node (lf 35737953542169) (lf 100066027552796) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 117653516173376) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862825560) (lf 9002749773083725561864) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945346057) (lf 1135006073083625524) (lf 8707800059272789360708) (lf 48929945346057)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 7969732107153134878732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 7674521155976508391444) (lf 11074084997)) (node (lf 125355399856260) (lf 7379400274593406222360) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 15033172008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246853) (lf 89620398735384) (lf 1153012775078117412) (lf 10537246853)) (node (lf 101716973625493) (lf 116558433779736) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 918833285130879028) (lf 14430150867) (lf 14430150867)) (node (lf 17248886993) (lf 1130537662861443182) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516339626117) (lf 1134996726899245086) (lf 8560262118987189125158) (lf 99516339626117)) (node (lf 499739) (lf 954848888547295260) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 9298077857433082495048) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 9076626821371245559816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094446217) (lf 116553870237760) (lf 9003083072441500418116) (lf 101715094446217)) (node (lf 117111478853765) (lf 9298077834343338311710) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304989) (lf 1130533258238197772) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 1153022669072302092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 7674728321559367811092) (lf 4764852231)) (node (lf 22542605918217) (lf 83567179005976) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 524332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 936856485035114564) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 1135014318682636312) (lf 9076680879959936892964) (lf 86871016292486)) (node (lf 65424633159703) (lf 9297870667660967264284) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 138550545711156) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 6051171642093026263048) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 98960543219756) (lf 9076680890955053170744) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 900806791724859422) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 117661435084876) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 8560226073697495678984) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 963880282359513160) (lf 1153049061244076102) (lf 1286173)) (node (lf 118210990497927) (lf 109955994976296) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 1071941932995690510) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 1153056753933271052) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153012773601722382) (lf 1106053)) (node (lf 999903581552459918) (lf 138549404860494) (lf 1153056758496673872) (lf 999903581552459918)) (node (lf 57730333745221) (lf 5235015720) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 1130522263792844822) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 9002749780780306956310) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 7822230218754297856024) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 12214255662) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792478765) (lf 1130522267685158992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 9076770951952484466724) (lf 14161191059)) (node (lf 1515577) (lf 918820090991198236) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 109956397858880) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805122822326) (lf 7674521149379438624776) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026202252887867526) (lf 1335342) (lf 1153049060304551992) (lf 7896026202252887867526)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1130493675550572552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 1152999579327774732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3490125) (lf 8560262105793049591822) (lf 872488965)) (node (lf 303139) (lf 1135030259721961539) (lf 9076897092324469669996) (lf 303139)) (node (lf 128106595147913) (lf 1135019264605519912) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 10939293740) (lf 9076861016248450646038) (lf 11476770955)) (node (lf 64325255864357) (lf 7896107267041817853976) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 963886874261880878) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936173) (lf 140751985139800) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321931657363) (lf 918823944785068062) (lf 8781478932684030279718) (lf 86321931657363)) (node (lf 3825639449) (lf 1008892084880932892) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 963886874261880896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 7674593206973476683784) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759285257) (lf 100066497396790) (lf 8560262135479863541828) (lf 31337759285257)) (node (lf 1614019) (lf 86866653610014) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 140747891343368) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 9002749775282748817420) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1153003977911222292) (lf 13221601413)) (node (lf 30239724216359) (lf 85772107743256) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 376876) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 1130517868027969592) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 900827138058944536) (lf 7969822192339821985828) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 123155503644696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 12080119860) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 140753863868443) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7822122132367603810436) (lf 10603749406) (lf 9003056034351061729318) (lf 7822122132367603810436)) (node (lf 417835) (lf 116558702215196) (lf 417835) (lf 417835)) (node (lf 53332287332377) (lf 13422411848) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131196) (lf 7969876220142187741192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828746454143238280) (lf 123158389325888) (lf 8560226107782356140102) (lf 828746454143238280)) (node (lf 7822338331541218279556) (lf 1134993975838097438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 140754333827084) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 1153030365653811212) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 8560181044298291658772) (lf 9597689991)) (node (lf 57727112241161) (lf 954846689523728408) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 954875276826345516) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171593) (lf 734173611149213724) (lf 8707755005684329529380) (lf 1171593)) (node (lf 93696104730989123407757334) (lf 819740897712603164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 1008906378532094006) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664461525) (lf 8707502788712033533960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879251) (lf 109964249595948) (lf 9076689898154307928120) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 1008893184392364062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311307448473) (lf 14362001486) (lf 119311307448473) (lf 119311307448473)) (node (lf 3514795) (lf 1153035862943596552) (lf 3514795) (lf 3514795))) (node (node (lf 33537050976269) (lf 112161125417036) (lf 1153056757825585222) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 123151745138728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 1130493676355878932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 6789140487533087719438) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 7674728318260832927758) (lf 1597573)) (node (lf 6509813789) (lf 963886881576763476) (lf 9003074076237361938520) (lf 6509813789)) (node (lf 48933703852041) (lf 138546787123240) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925351) (lf 1130494776941264932) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3449251) (lf 9002758787979561713686) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 7379517368183718068248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100948774286038799349235726) (lf 123151745286190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 1098992666072973339) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944596496403) (lf 1008913529384468508) (lf 9003056033251550101540) (lf 15944596496403)) (node (lf 3825655861) (lf 810733699129049116) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 13422362688) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 9076473698983914684424) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677910037) (lf 98960543318068) (lf 1153056756886061112) (lf 1677910037)) (node (lf 4228309039) (lf 7822230222052832739358) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 1153002877862707212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 9003056021156922195982) (lf 1409392645)) (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 138546787237928) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 711652308504789016) (lf 7231871364596804927524) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9298077831044803428376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 1135024762163740718) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 1130537662458789992) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108525670547) (lf 86866653634590) (lf 9002893904764476096550) (lf 117108525670547)) (node (lf 3825541145) (lf 900805692616146972) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1008923970718318656) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 9002758780282980319240) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 13087719478) (lf 1153040265016705092) (lf 5973155865)) (node (lf 1613893) (lf 1134993975837982750) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1130494775330652172) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 7674593209172499939340) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7674584206371291693076) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 7379409281792660979736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 12080021548) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274567) (lf 1130534360702631992) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863536651) (lf 954852741401444376) (lf 9002839860469435924516) (lf 43433863536651)) (node (lf 9002857884217955877012) (lf 711654506118758428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 9298059832039456702516) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 5460866824533992112136) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 10939269160) (lf 1153051258119880742) (lf 7822230220957885309060)) (node (lf 1564861) (lf 9298167905236374257692) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 117661166649416) (lf 6510288969) (lf 6510288969)) (node (lf 17249050849) (lf 1153029265873731592) (lf 17249050849) (lf 17249050849))) (node (node (lf 972878684850651272) (lf 1335360) (lf 1153035867104346182) (lf 972878684850651272)) (node (lf 1630279) (lf 116558836432926) (lf 1630279) (lf 1630279)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 9076734909961325903884) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 9076861015148939018260) (lf 10134610055)) (node (lf 57728185999369) (lf 83568118562840) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 14227767340) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 140750642962500) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026907785) (lf 107212853051420) (lf 1153030367264423972) (lf 14026907785)) (node (lf 101717107859607) (lf 85767141785628) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 109963377180726) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 6124985639985762959368) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834823) (lf 116561319460908) (lf 8781587028970692018232) (lf 100615582834823)) (node (lf 4362575901) (lf 86865713922078) (lf 4362575901) (lf 4362575901)) (node (lf 977398781112287384) (lf 117661971955796) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 8707908112678497615880) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 954875284275494988) (lf 9076770976141740277840) (lf 990878240020267148)) (node (lf 48933166964805) (lf 918833285130780712) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 1130512368053829652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 7969732108252646506510) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 8560181040999756775438) (lf 1597575)) (node (lf 4362313753) (lf 1135023662652096579) (lf 1153056759033544792) (lf 4362313753)) (node (lf 119310502125765) (lf 954873077803057192) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891))) (node (node (lf 13490135177) (lf 3375485) (lf 9002902903167637831702) (lf 13490135177)) (node (lf 12282405043) (lf 918817891968090136) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 112155421147182) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930598604) (lf 1130538760359821392) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190542357) (lf 13087506460) (lf 9076861023945032040484) (lf 46731190542357)) (node (lf 31339772715033) (lf 98966515908636) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748167) (lf 1008918473160097856) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597337) (lf 7674584199774221926408) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910025) (lf 954862082686738484) (lf 9002902928456405270596) (lf 1677910025)) (node (lf 12819284126) (lf 819741997895434270) (lf 12819284126) (lf 12819284126)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 6789140486433576091660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 1153052356020912142) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 16913031292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7969930299079227113608) (lf 1135023662652096552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121271134789636) (lf 107212584615960) (lf 8560036937906308562980) (lf 9887797121271134789636)) (node (lf 134702591025331) (lf 1008889885857792024) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712329) (lf 16912449582) (lf 1712329) (lf 1712329)) (node (lf 1941737) (lf 1130537662727225452) (lf 1941737) (lf 1941737))) (node (node (lf 117108525703317) (lf 954870333990141982) (lf 8707800042780114944038) (lf 117108525703317)) (node (lf 101717040857240) (lf 7822338307344378200092) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106603545) (lf 15033172032) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329366109) (lf 7969822176946659196936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119307280507029) (lf 112155286855744) (lf 1153049061109858372) (lf 119307280507029)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 1130517865075179532) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 7674674273965792755724) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 7969822183543728963604) (lf 2617319431)) (node (lf 126455045701766) (lf 8264852997332330070040) (lf 126455045701766) (lf 126455045701766)) (node (lf 59929625501773) (lf 116553870213164) (lf 59929625501773) (lf 59929625501773)) (node (lf 7986798663) (lf 140754334187576) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105863866925062) (lf 963877532842246168) (lf 7674728330355460833316) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 7526983236581629083676) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 116560312827956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 7674476113383164837896) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830836371463) (lf 116561319460904) (lf 7674728341350577111096) (lf 47830836371463)) (node (lf 2056381) (lf 86864505929758) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 13690847308) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 8707754990291166740488) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 918844288233209928) (lf 1153040265150922822) (lf 1286299)) (node (lf 98531217785703672605851654) (lf 123155906297886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376054815) (lf 936826796073680910) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 9003074034455920082956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 6789140491931134230550) (lf 13355901063)) (node (lf 128654337392778) (lf 900803493190025240) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707800064226900869260) (lf 16912449580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047028777) (lf 1130522267014070342) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 85766403784732) (lf 8781587017975575740452) (lf 1204243)) (node (lf 105015642742935) (lf 1134992876326158364) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 12214452278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 7674512142180183867400) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 1335340) (lf 8560262128882793775160) (lf 118208171532435)) (node (lf 8389107765) (lf 10603560990) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 123159664394326) (lf 761939) (lf 761939)) (node (lf 3358987) (lf 8781713103371979554824) (lf 3358987) (lf 3358987))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 9076843033735778336848) (lf 1302559)) (node (lf 57729796874311) (lf 12080021544) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564942032) (lf 1130533258775068692) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 9002749776382260445198) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 8560036925811680657422) (lf 155659)) (node (lf 855771350710796430) (lf 117653516173347) (lf 1153051260938453072) (lf 855771350710796430)) (node (lf 48933703852101) (lf 1008906378532012072) (lf 48933703852101) (lf 48933703852101)) (node (lf 843811) (lf 1130504671606538262) (lf 843811) (lf 843811))) (node (node (lf 9740061028098481635332) (lf 3285391) (lf 8560027923010472411158) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 6715425574329711493144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523139599) (lf 100060793061422) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726091) (lf 1130538759688732742) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 918841536836894748) (lf 8707836070477622345764) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 10469343260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 117659958689846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 6124994647185017716744) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6715326495144419672198) (lf 10939383854) (lf 8781695115361749106744) (lf 6715326495144419672198)) (node (lf 16980091061) (lf 1008893184392413214) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 1130481580922486792) (lf 680011) (lf 680011)) (node (lf 3326221) (lf 1153056753664835592) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3391821) (lf 8707800029585975410702) (lf 1597587)) (node (lf 1297089471254331416) (lf 14362632278) (lf 1153056760107286632) (lf 1297089471254331416)) (node (lf 114912455614601) (lf 112155421147176) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 936838890701586468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3506557) (lf 9076770944255903072278) (lf 2885804043)) (node (lf 29140480991253) (lf 10201071640) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791076940) (lf 13690830894) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1648378493358686254) (lf 1130537661385048152) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 83417800140907063963435012) (lf 810734798842003486) (lf 7674674288259443916838) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 918820090991345692) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 123151745400896) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 1153011673687425032) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677893641) (lf 1135014320561684532) (lf 9002947964452679057476) (lf 1677893641)) (node (lf 581699) (lf 9297978755151535980574) (lf 581699) (lf 581699)) (node (lf 9224371956932425629850) (lf 1098953083653939208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 8560027917512914272268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 7969669061156398088212) (lf 13221568645)) (node (lf 1026919682161262724) (lf 702645109988229144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 16912449576) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472325) (lf 83567380529176) (lf 7231952429390097743908) (lf 13758472325)) (node (lf 134702591025317) (lf 8265105198911463276568) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 954862082686713908) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 1130538762373087342) (lf 2105577) (lf 2105577))) (node (node (lf 117108525670533) (lf 1134993975838007326) (lf 8707836071577133973542) (lf 117108525670533)) (node (lf 516147) (lf 1134992876326469660) (lf 516147) (lf 516147)) (node (lf 5973401625) (lf 112163608428616) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 1153022668803866632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280490633) (lf 116561319460928) (lf 1153055658179723332) (lf 119307280490633)) (node (lf 125908377247941) (lf 112160789856286) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7969876222341210996748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 8560172037099036901396) (lf 2617434119)) (node (lf 57727112241189) (lf 900803493189976088) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 918844280247222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 1130517868833275972) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722761) (lf 10939990040) (lf 7674737337554715590692) (lf 9597722761)) (node (lf 93696104730989123407855654) (lf 86871887822876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 918834384642506806) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 6124958618387998687240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546408279781031942) (lf 10939269164) (lf 1153029269094957112) (lf 84023517546408279781031942)) (node (lf 2056371) (lf 918821190502776862) (lf 2056371) (lf 2056371)) (node (lf 119311441666201) (lf 123158993305676) (lf 119311441666201) (lf 119311441666201)) (node (lf 3350935) (lf 8707800026287440527368) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 9076861042636729712710) (lf 1946329101)) (node (lf 1035945575462789314) (lf 117653515894824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123160269340830) (lf 1130534357884059662) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391797) (lf 6051198666989325418510) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7231952417295469838350) (lf 1138821)) (node (lf 8191210140077751713934) (lf 138546787237955) (lf 8707908156658962727000) (lf 8191210140077751713934)) (node (lf 48933166948361) (lf 116553870213160) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152083657170950) (lf 3375481) (lf 1153011674626949142) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 9297969744653746339864) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 112155286831150) (lf 61028331806735) (lf 61028331806735)) (node (lf 59930162339885) (lf 1130531063778312272) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161207443) (lf 954848888547205148) (lf 1153040262869221412) (lf 14161207443)) (node (lf 35737953558581) (lf 1008892084880785436) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 954873077803057216) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 7969669054559328321544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900678) (lf 548910) (lf 9076861034940148318264) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 810734798640676894) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1130494775062216712) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 8781623034677966864398) (lf 1409359877)) (node (lf 319523) (lf 1135030264486920288) (lf 1153056760375722092) (lf 319523)) (node (lf 119311039013061) (lf 13690830888) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 734172511369134104) (lf 9003083047152732979222) (lf 13624254603)) (node (lf 64325255864341) (lf 8265042148516679974936) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 1008922871206674478) (lf 14027432137) (lf 14027432137)) (node (lf 1958125) (lf 140754334449752) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 918821190502998046) (lf 9076626837863919976486) (lf 99516071190675)) (node (lf 35737953443865) (lf 1134992876326354972) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076770979996205891734) (lf 1008922871206674496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 7969741112153366380552) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945329673) (lf 900819991971561526) (lf 8707836088069808390212) (lf 48929945329673)) (node (lf 1630403) (lf 954849988058808350) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 140754333794312) (lf 8389402717) (lf 8389402717)) (node (lf 3244321) (lf 9076536751577721241612) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 6125057704176870785044) (lf 11074183301)) (node (lf 25841275035655) (lf 711652306692849688) (lf 25841275035655) (lf 25841275035655)) (node (lf 13758980235) (lf 98960341893164) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1130522266074546232) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 918817891968114712) (lf 8560118002699601379364) (lf 1171471)) (node (lf 9002857885867424759972) (lf 138548666662936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 7527172400960118521908) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 140754334679156) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 13087522846) (lf 1153049059096592422) (lf 7822230220957885309074)) (node (lf 1007667) (lf 8265105201110486532124) (lf 1007667) (lf 1007667)) (node (lf 5973385289) (lf 7896161336625625464904) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 8560172030501967134728) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972861642219094152) (lf 138549404860480) (lf 8707800060372300988486) (lf 972861642219094152)) (node (lf 8412634141899923931268) (lf 10603839518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832738461) (lf 738668406630473742) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 7969930265536739541004) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 8560226080294565445652) (lf 10134560903)) (node (lf 31338833158153) (lf 963853888912687128) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 13690830892) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026924169) (lf 878288799225069596) (lf 8781541981979301953572) (lf 14026924169)) (node (lf 135802102669491) (lf 85766202261532) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 12214337590) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 1152999579059339272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87421443301511) (lf 112161125400620) (lf 7969930289725995352120) (lf 87421443301511)) (node (lf 1548349) (lf 1134993975837786142) (lf 1548349) (lf 1548349)) (node (lf 123709622395033) (lf 15033172046) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 8560262102494514708488) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 112163272900684) (lf 8560262142076933308496) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 819754091852234792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345490649) (lf 1130494775867523092) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 7231862345302922264590) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 9002893891570336563214) (lf 1138823)) (node (lf 4362330137) (lf 1008922871206674499) (lf 9076861052532334362712) (lf 4362330137)) (node (lf 57729796874249) (lf 524328) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 828752499644497956) (lf 1990887) (lf 1990887))) (node (node (lf 10268778629) (lf 3539321) (lf 7674674279463350894614) (lf 10268778629)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 138546787123246) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 1098992666543030352) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 9076843009546522525732) (lf 29139004465171)) (node (lf 35737953558569) (lf 7379508363183486566428) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151174) (lf 112155421147200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 1153003977105915912) (lf 7986815065) (lf 7986815065))) (node (node (lf 13745439023113) (lf 918833285130903604) (lf 7674737355146901635140) (lf 13745439023113)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 6051207673089068548108) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 1153049057485979662) (lf 2483134469)) (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 639016) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 878288798956634136) (lf 7305658340891777351716) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 112160387203096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712333) (lf 14362001454) (lf 1712333) (lf 1712333)) (node (lf 2105583) (lf 1130538761970434152) (lf 2105583) (lf 2105583))) (node (node (lf 117110136283283) (lf 107212987547678) (lf 9076689888258703278118) (lf 117110136283283)) (node (lf 101717107974297) (lf 8265042150715703230492) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 1135024762163740736) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1153012773199069192) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 109964249595968) (lf 8707908145663846449220) (lf 48932092846089)) (node (lf 46734412161093) (lf 10603724830) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1130504670935449612) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 9076545758776975998988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7969732111551181389844) (lf 1105927)) (node (lf 127005875298439) (lf 7526983234382605828120) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710789) (lf 100059853537324) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274535) (lf 1098979471933243419) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 954846689523949592) (lf 9076626836764408348708) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 109963242962996) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 5534653800828964536328) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 109962102112296) (lf 1153052357631524902) (lf 1237015)) (node (lf 1548467) (lf 123155772080156) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 123158724870216) (lf 6510288921) (lf 6510288921)) (node (lf 17249042656) (lf 7674737322161552801800) (lf 17249042656) (lf 17249042656))) (node (node (lf 237595) (lf 548928) (lf 8560262136579375169606) (lf 237595)) (node (lf 47834058006599) (lf 9298122870339612098590) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338127) (lf 882783600545136654) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 1153035863212032012) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 1153051256911921172) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 954846689523761176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130305886822541) (lf 14362001452) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 140754334285892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1712269) (lf 89620667023388) (lf 7969930278730879074340) (lf 1712269)) (node (lf 135802102669479) (lf 954848888546983964) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 7822338321638029361206) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 6789068426640514777096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 123151745310764) (lf 9002947957855609290808) (lf 118207768879239)) (node (lf 8389140541) (lf 954849988058644510) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905540248) (lf 123159530176596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 9003056017858387312648) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 1008918477656555596) (lf 1153040265822011472) (lf 990895282651873428)) (node (lf 57729259987013) (lf 954862082686615592) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 1130517865612050452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391803) (lf 8560027918612425900046) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 9002902898769591320590) (lf 1204363)) (node (lf 6509797401) (lf 1135023667417153620) (lf 8781713156148537688168) (lf 6509797401)) (node (lf 128106595147973) (lf 963880277192015912) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 891802894427799588) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 3391869) (lf 7969930271034297679894) (lf 900803497552822404)) (node (lf 12148170899) (lf 83568118726680) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 954875276826345518) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 140754334384208) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 89620801224734) (lf 1153051257985663012) (lf 46732801155093)) (node (lf 3825655849) (lf 819740898383806492) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 1135019264605519936) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597305) (lf 7969732104954111623176) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410071) (lf 954870335466537012) (lf 1153030369411907652) (lf 3825410071)) (node (lf 4362592313) (lf 7527091324072197799966) (lf 4362592313) (lf 4362592313)) (node (lf 1728715) (lf 1130522262853320712) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 7231862344203410636812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 9076897040647423164430) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 5829873772398985314328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560226109437932765320) (lf 14227767336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537246859) (lf 810737553325326360) (lf 8707610890496253411364) (lf 10537246859)) (node (lf 103916265447589) (lf 10201186328) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843409) (lf 819754092523339828) (lf 1843409) (lf 1843409)) (node (lf 17248919761) (lf 1108015261108060268) (lf 17248919761) (lf 17248919761))) (node (node (lf 99516071190661) (lf 1008895937332641822) (lf 8781587019075087368230) (lf 99516071190661)) (node (lf 101717040857240) (lf 8265060165114212745244) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348809) (lf 16912449600) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 8560117987306438590472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094462601) (lf 112163272884288) (lf 9003074065242245660740) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 918821190637289502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 972862741059141644) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 8560117989505461846028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 1035927981061849222) (lf 86871619387416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 117653516058668) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593105864873598982) (lf 1008895936929988632) (lf 7969876235535350530084) (lf 9961593105864873598982)) (node (lf 65424767508503) (lf 711654508266242076) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 8559919828922833928200) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 1335336) (lf 7969876246530466807864) (lf 47832447049751)) (node (lf 1564851) (lf 810734797835272222) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 8265096220299510841420) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 9002902895471056437256) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 109956397858851) (lf 8781695123058330501190) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 138549069316126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6375989279) (lf 1130517865209397262) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 9076861010750892507148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 7231862349700968775702) (lf 13356032135)) (node (lf 59926403964965) (lf 83568118579224) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 98960341893166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282128667113555558440) (lf 1130531063107223622) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 107212853215260) (lf 9002947946860493013028) (lf 1543675923)) (node (lf 135801968320663) (lf 10469310492) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 7896161326730020814902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 7969660047360073564168) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 548908) (lf 8707836081472738623544) (lf 100615985488007)) (node (lf 4094009373) (lf 86865713938462) (lf 4094009373) (lf 4094009373)) (node (lf 1007709) (lf 138552827412566) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 9076861008551869251592) (lf 3178765) (lf 3178765))) (node (node (lf 2080563215) (lf 1135019269370642508) (lf 1153049061915164752) (lf 2080563215)) (node (lf 44535120453641) (lf 100059853537320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564909264) (lf 1098963531162615828) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 9076536752677232869390) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p32051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc02e808f8cbe4c22000c08f0002024212fc2f704bd4a9e1d28033077d06ee0dd92a6a70f0eb49c3538d8da21d2437a50f9a71a43e2979d2f3101d4e560198530a72708cc12e5391a1fe4e3e3688704a70f01449c3538d8d8e440a9c5c22f0cc2094a95bc669256d02860b0800b03fa028406980e51fe54e262928708a70f10c41e852eba5d60f7a9c2c82126e209429c1c3a70cba142c1ef5381801a00749bfc64909e20f429bec26d0cae06949bdc08d26f31dec3fe887d0cfd4dde938881aa6eb003400c937389ea0b240a8537190be1f1a9b7c1930396071487b90550a1a03fc9a8536d8b3611e29b5c3f70cfd4da630e86a8a6cf4b5443a53658c3a1bd2298c3a50c6e13441df452f8a5e1664298536380fe4a329b0c4d3077d4d7e1d2806907ee14549aed34d269e05929adc64909e24b8291dc3ad24754d6602d8165000a02329abc2e526714d5631790dca6a71c8c38e90cb059243fa9a8c3a707be058c9a7d335103d4d3632e851507bd4d2e046934990be1de29a3c1c1268b01bc04f43098ce201cc1f64307860e0d7c184534380c207fc0b153418c7a1a0a99fc0610146002a99cc22f26714cf6446878ca677148c1f64187802200340c353398cae019c1295337875e0f9a99ac8870f350b5e03c83ea85a70b5c1ab82d2a66716fc998c5e10bf1212603f8848a65f05cc2f2852ca65b04f42e58500a65714841f344ad895a1bf2629c18f19960e04627418f86ee0dc41b98c528317063c00c818aa65308c402582408dfb16fc2b485f88df31bf430786f88187007c0619242a64f170c25c93258eaa17f2991c287264322943ebc88b0fad4c7e37086e51a614c7613d82948493193412444eb89d6169a98dc6d10ded4c66368835b8c921bda106c35b06aa178c10642618736098298bc109031108f61168037050208f2386c7350ead1c2638486170e194b761a992dd1139043e0ef810f0b4d4c4609a93108c030eb42df85c107a517fe300858f0bfd1fee1a9880b0ff54c563818a9aa6270eb432483d30b9613ec91a53118b9648d2987c7070e0a0bfc295530d83ba07e2985c5e30bf14bae975808ea5db017c976530985ba094a983c01b0c4d4c163309303874e0f72980c3ad079e003c2285219a4321c7c38e9182a43346443919218a5ff0e9c03583dea5fb1c54389917ca5f701440a652f9845e0674172808704a64bde4368770a5eb19bc038825c8f6b1ed4979c89b0ee54bc643688749073217c41c52efa5aa20ca976c3a707ba022c975c81911321dc2974c41707fa3662973ce5905563802972c4db25c7228c420c89510814b861d68433008e0f4236ac6270e6e1b542d352df874e08bc3df881904a61c0c1ef52dd91561fd296dc3910741224e45187290ed31da444952d986ee1d0296bc3a507790f661d383d8a5ab226440c52d385ba3002968c22d04791d063998740a087069c0ce81b120851cfe399873ea59b1cdc96652cf874a18bc20483bca59b1b4c2d352cb82120532964c4490b5a119291ec39b24791bb62e383c108f51ba637686e90c4d4b1e1c086910e894b164338869100d082e0ef820aa58716ac2a485ec8ea321443d341558b9a1d420a7c14f00220552960c007000a116c05d52bf8462011432582c7048d4af602883cca577002c3afc75f0eb90fbe03e83af0a4e19c41f752b98c7e0f2a95bc233256d4a561d79294a56f0bd412f52b589ea15ca27bc52107d913a627484f70b4d4ace119866904b94ac617f929aa55f19c436882f90e154ab62e3847ea5570a7418152a980a205428fad1f522de45c438b9178a3eb47d48f7871b23f947d6391871923e94a9e084818ca5330ebc94c52a5875a08c40298028a547226c3c94885913222126f2cde71bca169a950c64d00a60f3a94fc85f10294a7644d87b4a5371b4438552998a46108c1f44425884a4a5e3339290a52b148c21183ec8f7b148438547678ece1ef20f1c0290167078c0594853910e214a949c3af07d14a461d783eaa51b0ebc946528f803e0642946c67507d54a2e339825ea51308cc1305287895a17e2942c147026a00a20a0c131028200a20fbc5cb03ed4a0e2e384fea50319c493fc3af07dd49f61d7867507dd1e0e4468782905f22ac417527b902649e644387949103223444052778b8617145a047ed8b8211ea3b7c76f0fd949d62e1838724e71cd43a852719136203a424c67504bd20c645588488ed71dac418526f90c61f4e45087d2a4db1e8c431526b909222ac44e48518ed221323f9c85110d21fca932c1dd24c949a63f488950f41499e0b981d2a4cb17449305263901e226c43b5261871207e292fc6e106fa1d0a92ec60b0e0d496e3b688a6a4b319ac383525386f6494a92bc235046e0db292ac32719ad49063999240a4a71ccc2de86e10e851e7e450879ea4a3491c1d0410f821e082a927c8010fcf22843f3524d87620ecc2d3524b8a76130c26f52498e660c9c37083a10e82491e3d18800a48b0e1409d9234a48707e40fa838502a149062de8742a47f050c0ea523d83be05c4105523b8c920f42436c8990f7d20263b788088fc71dbc3f1475b8eb621b430447df91161f7a3edc8ab0fb548e60ef820c913f131428047a39142227a3b6c76d0f4548de30e860d0712174491a81f70ea604ec37d41f783ba04f40fb523583ba07da226c44d08f1) (ReplayFast.packedGroup 6 0x43741f8883f2202212403f90b927c64d5a424d0f91e3a06ec20290e707e2104486e83ad07d120fe1d6867126551de64318777914220fa0ddcf1d109242e402e884921721de49cb81bb24c243dc78e850921f21c5c38e910121fe440c29390830eee41549cd90dd0c5e00cc9be48498ef24e5c930884921ed1dde0d286d121f200bca0c877701fe1dcc3bd82d911361ff492c880f0f2621f487e865126c2437498c90fb0c5619fa98cc649271a1d242669319054604aa9b0c3a50c5e4d823bcd3970376142493090f71e3a43e487383a70caa017c1ef881b1032226c44c880f0ee21c7487f941920aa43e438b9101273643743178033011a154c1df41bba72e498487b8f1d21f21c5c38e910121fe440c36893a52172195c02e877921060be494d92590ce243f487393851fe601d40dd905528321dec3fe887d0cfe18ac9d9c6c121f51de687c871722021c7487f93a5217201740d287792832023482a8033273643723bcd0f9274a42e432b877b0ef21ff442f88230f8e4ce416c929b0ce2439c1d39416a74b19cc17b929aa72f49849acd41521ed4bae03e927c89f301fc93e44eb89f213aa96fc2d905ca4f3c85c5261a1f23c74930850925be1484880852321064e6485c935705ca1efc3e28899110e1dc43cd819d26b1498696f8f1d25d65034930537f845e0a3c1285261a6fe4ecc84192eb1e3a43e4712939722021c4488190ff27ee070c08484f5059215cc0a8814f0df217cc0249260a72f4dfc96f93b3210601f49758f1d05f24e5c9dd537fa5be4ecc841807d25d6070c78e90f90ee61dec3bc93a511361ff442f90b9101e21f43e3822f0cae094c16c81bb031a4154008802f27fe44041d790f90e2243fca1190dd083a4dfaa11d0f9280318bc33f53ff80fa06ec82a90f90ce24fcc94d841d21fe437431684d927b70e941df53b39e3a4ecc0ce93baa76743e43bc885f0f8e4e9485c935728024ce29d2d2df273308cc03f867504b94bae97590caa72308bc12952eba5d64b7a9aac22f0cae4eca975d0f90e3244043389390a5bf3c74873805f26aa43e432a83a725be14241ef881911321dc49d2882110be1f1c97585252776440438890ff283e42e4117825305b24e6419e52eba1063c7487392df0a12067487c8655074e3c7402f92eaa74b064c0e493a4a5bf439c9aa93ff2106070c9ed91011e3a017c87c86550cf21c4487f941f21724b7c44c87712776069c82a82c9021213d42ba92a9087d507e17a8340a7ff4f6c88090e726aa3c7402f83a7269a145440c88990ee206740468a6f005e072482a53dba1ce4d549ed82f90e114e5e0dd9396a70b08bc303828f27094f6e873935527b642e48418f1d033a420c9dd90f90ef2217c3e393ff26714d56a0f90b921963c7402f94230ef24d5442f91010f8e023aa11d0cb1e3a06c49ddc0011e394d5687c86550ef61ff443e90f90e3e43fc9dd867f09e24d52a0fd0cb21f24ff487c8655074e3c7402f941f0a120f7c40c88990ee2432c29294232105507e86590f927fa507c865542383460002385c2ff0e15508603d928b84660bfc945470ba1f21c7c38586d121fd507e3399391a1f21c7c9c8541da83643e2a0ad41521f11dde02d94190eee066aa05c2332815212687c823310920bdca0dc7172201506601781af0119505e28683dea82b1c8c865541380fa0fa2a08c4f3039215d2a07c71f21fd503602e940d046642e2426c84d112a2162a06c05d00b642e4841940b85ea2122a04c0af0b4d501e03c927ea80b1c44880540385f24e22a00d3ff22014e6e368864927354ffe16c870884bf19cc12f53fba1f219541d383df0a124fea9fec71922014eee87c867f0e3e18a431590ff2776440a9fdd0f90e3e1c6487f91010da24fe63398704a7ef415401781a70119066e07f819b02c94f960e293e4a7eb0fc494853a780fa4e9a273c4e70b4d4fce1d7807d0a4e0fb29f8c66707d70ebc03983eaa7df07f40c453ed81da3fca9f5c0bb051e1dfc06e878991321e229f4c01f01c94f9e0e393e58086027a444c4f10ae91a9635287c90ffa22229c3c63f270d4f8e3df88990ee2021a9c3c4f3270d4f8645587f506a51dde3cd88870eed4f7e16c8340a7bb03fc0cd84d3007a04aa9d1d3a325c243729b7c1ff26dd058e01780ff02c602229edc2f70e11181e32c84912605058e3b888990f2e1dec3fe88230ee6226c3ae83a707be058c1ed860701a6002a9aec51505be4d729ecc38705994f5e16d938aa7a30ebc9e853d58da21c1a9e9c3af0cce4f4621683eaa79f08cc42445078372027a281c5030b22141a9e6d055219643fc16982af15154f2e0ca9054a79300e407f84d303ce04a29e3c70922014f1682a8fa31c4a079c52281f50b9617142bc53c3875a0f429e0c06b01e603b47d18ff301461244147930301ba4efe99e881ca77b172c0fa53bba71a43ea9dcc6830c1e1c129dbc1ff16c94ed6334939d886a4e729d9c2db04a54e8e27984f5274643729d8c2c106854ebe16484f50df5023e117808ea75b1a1434a53aba4f60efa9d4c2a305820b0c82a90ff09b203fc09553a78cce0ebc214933aa6e34dc441053a5811a00bc82a44f7875e199421484f6a74718dc87f53a180be4e0a437c89b10de18229cfc667083e4e7631f8682a73713ec16486faa7330b249cbc1a720a94c260e183408123)) (q (ReplayFast.packedGroup 6 0x2840c990e7000a43e471280430f1a43dc17983f107ee43741d6935b09e643fc1e685790e3e170486593e5276203cc00c81f902991e3687c872326a60d0c86542f3800a43e4873865505e61c2e85c870b22050bce002908321ce08cc179881d111a03cc076878d1f463fcc05181ff01b6124497a90fc85e7439c9fd82f321951e6e2f185768ebb21a43fc43e783fe036a19fc23325e90bce0028793220201c411990e7074e4d340b1908285df001487c862d0c5e43fc9ad90dc8143439c00290f9014243dc20087230e2e432c88091030f261d7485c40a18142439c00290f9038e0cfc1f883f70cfa43741d6935b09e64b8495e90ff0c261914177871f0e22432c880834105e60f9a3c9c07104bd0cfe873833f2172440c3aed0f90caa0014385d3c10d6e43f21f3d083000a38940768ff3040e07fc52742538ffa1f2206ac0d521f21954135825321064bc49aa425381aa00140e390f90caa01bc0848253113221d433f433f800a02840e3804321ce43e403883e721061c2c865825f27ce4404219871121ba43fc27a82c9067e054416c80fd26bd1c2e002807121f21c6478e910087cf43e494590cb07bb1c6488086730a4a1c2a1dec26b26a9094e11783a70f7e206412983df05b214240c642ef808601bc08492cb005203242e781bb889e11fa06ac00521f218a431793a2814343e48738655000a41540dd80a108021c5c88080d5068206fc841936f27d9035687c84010caa0e9c16c82f9210614340cd934f07bd034e0f380ba814306ec873800521f2389487b81cb01420fdc86e935b21fe19f4388910101da49647f98341210607fc1798207149d02860dd90f707ce42e482a90f921ce0e9c98c9083014243fc388910121fe00140e5905506820d0c17782d501a6437421980f32789034e87c862d007a13649d593a8814300140e593df000a4d6c86e803d01fe08bc87c8655074e028412a87c10f921f1444d87fd110e1d74411879b00160f740b080d327d90286002822f267200149ad90dd03960d0c87c80ff007a18bc32a83a7000a0a8c05093031036226c407875d0f260ef40058127016e4d0a050d0f90c5e001435790fb26a20ef440688990eb21e5c00580a101aa4b7a9a8c00508c24d0e0798fa2a67719ac3825319a0aa001487b925921ba00f487c8655074e4c641ef881b1136001492c90dd074e4d0c88153198a124c6400290f724b2437401e822f21f219541d391032686226c3e0933b04a94d0e87c862f000a203c1de80f31f4611849d9533b800a1adc99cd0fd051e4fb2995d40322014bc6978867ea6330b6438193c6a5bf01b47f95259808e10cc9a343e7837643e4002807104be44041f38005037601c412f91010466415487c90e70e2243fc9ad90dd2516420c07f925926bd4a2e002926180e221f61198162837706ec9ac44cf8e4643da0ddd0cb21f2439c00281bb07ee43749ad940e837714d4865905521f2439c32a80051c4e388c0dd9083038221f486e862f24c242e4117826b0e3244041df825305b24e221dfc03d074e1f043e4889b0ffa203c41183bd077e0f7c1ee84d7099e176c224884d8b1a213428d5261800a06ec84190f900de432c94593fc90fb00149ad8433279906ee865905521ce001407f887d220206ec85c80711e3906ee87c826b03753c76339939290fb0e9c9ae4849a6ce19fa0ddd0f90caa00149aa871f0f9243fc3fe935b10fa4374317936a800b43e478e81bb04ea432c002805f281a439a160c6752725097616081c90685001678e90f9037609b485c93990009058e17a8258800b43e478e81bb04da42e411982752196001412e9082800b3c740ce90f921ce19541d38f1d080a058c28483df103e221c3cd881911321dc40dd826d2172212403b8ff3011200149a14849a1f2439c32a83a71e3a10140b1850907be207c443879b037609b485c8233109200140b2925985b20962424d0e721f219541d38f1d080a058c28483d107bd058e87c8f1d037609b485c823304ea432c0b1825d85ea01ec12c4163a1f23c7487384050caa0e9c0dd826d2172420c12e80771fe6058c87b81a50a1a0f7c40c889903fe1dc49a880050111058e87c908302c6415478e81bb04ea432c12e81c926ea43fc13690b9280a20fe119883e84bb420c87c8f1d037609b485c82752196097c880825d07cf1c5c87b425d9e3a067478e90f9037609d4865816320aa072487383a7080a09b485c825f22024d3440f88870f36145411986791c4a2374556843f09e6014412e82590c160b641e9816501fa00a40a680c38b9e030a0b1d0e707ce058c424910082c743e478e81bb04da42e403b8ff3032e101428a8162909343e478e81bb04da42e41198275219620fe17b867304b50f9e78e8197005e43e48738405074e06ec13690b904ea432c12f9101269a0f4640c88990ee2022212fc23304bd06ee78e90f903760fc420884050832437487390f7075a0f4402b805d00b642e4841867526750f4678e90f90376104486e83ad083243dc20290e707e220fc279805107a2182c32490ff07ce1484a02483f9e3a43e40dd841121ba106487b840521ce0fc441f8523075a504a41fcf1d20aa00bc87c81bb083243dc20290e707e2420c07f8197107e1424290910125be05943cd88870f8a4ce49b190b8907f43e478e81bb083243dc20290e70822) (ReplayFast.packedGroup 6 0x4dc471152b788b64b3a94cc3fd07e64382876c45308b6117c86d90ed0c8a0f3a945c71b2531432e0379293268e027c0dc928b000a03cc86590fd25431b1c2ff50f7861a0b4c8298fa121ee43c287ed0ff21fa4a563598ffaa1fb3fc424786b321dd432e94980052196508487c929521fa3fec7f8848f21dd43f687d8d4921fa2cd4950905703ce3e92950c50b25331c8c88b5295a1fa3fec87fcd4b0bd6415c7d281e7166a07d40f9858f06aa48e495050cb800a4a648658d4d09163fac7fb8f891fce09ac0f39294a1974a6486581f503e6163c1aa923921fe4a866a58d0d04362ee294cd0b721d643a48298fa104d617ac0f38c2198424a5687d8af0a517001445090dd0c7e0f3c2299277914203cc35992b3251642dc7f890531f4243bc03180a303ce00d4147848f24ed4a2e0b183fb1ff63fd485d90571f4a442405181e7006a4faa93bc0dd01761e043c5525f817e00a2921c109262e0634920c39b246f178c91c51038b8a0e149865101a78619247fe50ff89163fd43918ff6a1fb43a439190eaa1f717140fa4ffb891612247fd48a1914243a41fe9104a1f319bc9c950f783ce439e1578b16a1bb437487483f321bd437620383fb21b5432e86590571f4a42ec88290e903ce09ac1fe8af0a19717ac4508c21166e413c135905903ce3e9a827d04f03ce3e6a85cc5e90aed297682c83fd20a522ae5528a5d0426292a352c6850d49228620983fb21d5226e33a83ec9133199c1f648958ce64c3a446c05b25f1222e0ee9242910f19649c2487383564f22438c739246d029e1d680a690d307249b94867874e4d3242fc06b27ad217638892fc90b71ccc963485989364b223a3c7330e8d08fe116823e83e3075c0f843b9874a0ee21ddc3a50775080e0ec820284ab08bc12a43df874e0f7a128c22f04a1202e399925e8e871ccc3a143db874e0f6a1f0c3a707c11d1639987448e17103438547ab90161eaa3d2c80b0f491df6434877c908b21a4433482d90d221123fec86910591d963fe87648f231ff43c847878ffa1e1a3bdc7fd0ef51d8e42f87629043217c410482b911620aa3e7c88b0f9d1fa644a87e88f9b22543e6476191421d821a9c8a106a5209e45088268fef22ac3fb40a9915602a23f7c8ab0fdd1ec644387b0906f223441b47af911a1eba3c0c89b0f011d6644c87588c1321cc304485790e218222c6c85d0b19215642c858c8fef21542c6477d90b616323b0c8570b190d4e3fb835281531df4054400b8ec2002a3acc75900151d8e3b1800a8ecb1d9400550838cc201ac2459302a0ab07749de4ff38cda4cda303c0650c0d3e8e0e493749c4f17149854e258aba4cca711c06b27150c261d783089033100c9d042d7875e0b5a130c23304c109261188248847b18d411e481580d64c120aac73502a9203e1d692bc8ff301f494c47f5875a4ae23e4c07d252909f62e09276822307840884235846a09f212dc23304b511461d8845083e707740f941f583ba07d20fdc1dd03f5091e1188246848708c412142458462091212cc23304b10f361d683cc87a70eb41e9474f8e6a1d3a3a6c7350e991d2e39a874a87db0ebc1f644cb8766132a120c231048108260ef8208841f077c107420783be081a3a9c7350ea51efe1c19240879f0eb41e743cb875a0f2a3ccc67127e51e5e03d92b687bb01dc95942ef875a4a820b1c06500d63faa053c475079d02861b283610605001617790e7014201ac85c8233000a029c03783dd02c6432a1eec0a705de439c050806b07ba42e21f4c16900510bbe00280a700de0ebc17790f708560fa23afc78910190fa629183e8899f038401442ef814e43e439187170e3a432c88090ff0a4e4aba053c005014e01c484182ef00d2439c33a929121f21d7c865800521060bbc03490e70856133a3cac07127250bbe3af8005014e01c405082ef0cea4fd23afc797000a1d7c87b80a700e2420c034879521cd1e5e002875f21ee029c03880a10f2b19d43c6c42b25211d7e00280a70f265072170c4212521029e84190b90f7e1d7c87b81a1210642e43df80a720aa1f243af878d21ed029e03380a1000a1e6421090dd074a0fc43af90f7061a43e432b822f1c4e388c07f84d30e1600f440a880d1026217c44c88870f8e1d643cb879500164f7409487f91fe6029c170825501a20582170c37b05c20b8c1a987f511561f9438e82b48ff303b400247c9800a02743cc475d8b1a0d4c3ae885a8f8b19c4948479980ce02843af90f7000a01cc94890f90ce2506a3afc00500ce0284039842b0ebe00149f293ca8ebf00149f6800500ce02840fc910105ca08bc00281cb014210ac03993e5013e03cc82a802b008e3e8c07f90dd03fe0e940b0933f0ebe1e623dfd0f92196133c84190b9219643e403380a1000a07e49fe42ef85de4d62385c03d26c10bbe8418005014201cc21582ef03964f9c0799055032a4f121dfc66d25210bbe87c8005014207e48808719219507e621583af0a420c22050c00521f2439c0fc80a108020fdc87b90dd26b643fc38f87112656432a06ac2f90681028687c90e70caa001438581f901aa432c0508193283d03560fc8157014243e48738655000a389c71187230e3e1c6419a832121ee43fc177935b21ba0f7485c80d527160efc82a43dda1f21c8c1ee90f683f3028484181f927950bce9bb930283f3))) (q (q (ReplayFast.packedGroup 6 0x7fc05d877f0f0a1e243d880db093a089a5d4d08107e641fa3afc00b0206001456d875f1f123fbc7f48ff517523fc4034850d20fa3fdc0028adb1a1941f601c8655256e352e9bb83de975301cc44c8ba91fed1d7e3af9355000a002c56d81031a9643a4842848b03fe35245dc8515040e44341cd87089a9700143af935500162b6c081908d20fa4dd40ff8d4b0d664dc26a5cd4b27122ee2846c0051f2e420483f85eb0916116c6a58d410b8211ec820c59b0bf10bce01c92b70caa0bca439cf97210e420483f86550916019401c82f3256d1d7e945800500162b6c081904100c221cc021908d091641f43af508da1b643ac7d0937521da00e495b8811106e12aa439c0050206002c56d928b2082018443990e921be44147d29057074e122c01c92b7014603fc4ef935c90e741f486d90eb1f42414c01c92b724f621ca83ec48b0a1a3522820cf97210a421c840907f0bd6122c22d8d4380724adc2518ccf906e204258bc2db04d630023afd0df220a3e941f380390ebe4ada56dd0dd00e6226499990df08124412005c04700162b6c7c48ccf038e072c9ad8fe71fda3ff416981e7055e2c5c82a81f50b9e0f32667c10315b6002c0028ff5199e3fdc686cff502063fa49aa8ff10a1a00143598ffb1a91333e7f4804703262ea47f880690a1a19541ef881f10a617ac2ad871d099a44025d4c3090e2e3ffa56dc00b008e0eb40818005175218fc9aa93c31a1a071c0e5935b0ad6415466790e70916278404981e315b534360238ba90c7e4f0c9aa800b0206001482081c51a8641542ff93890d624dc4686504180162ea431f8005008e0f3c9e19355075a040c0e8936f0262410424589e1012600a4950844f1a9602cc9c28361040e2ee2820d0e921921c848784ba98016011c1d68103000a4a2c9be81c703964d6c1698ccf09162784668809317522eee0f181ff1771078e104859903c52ea6820907d055e423256dc1ff15b62eec1108ba8a1cf0b4c820907d211a439c87bd38b1f2d333e1698fa12192414c87890ed21ee0abc0fa85cf199d4e5e1e783cd0c9214029c6cf970a1a3e929bed28b0016040c002937d038a350c87d93891a1a122c84090ff03fe2b6a686cb351772084c68653898bc6082287fcfa103ce414a6a1c0050016011c6a1848b21fd350e7d09375271243b40fa85cf1a854e2e0f3904087cf3e9484280a307cd4e267d0937520a6079c59b537d800a4a2c0058047020607449b7937d00e243e49b393711772432c0ff908d0e4242129c2c1ff0bd642129bec103000a4a2c005937d0916352460d93730a1a421c83e826b20f54df687590e90e4643229bac5eb21d14dce866910504d642ea9b8c48f091643ba9b7c4fb24754a2e0399292a11f4a2c86b8717219d002e005908f26b31b1c800535580e62262847c093211d49de7d083fb1f49423e00593b5211d078e103820906be0d842cd811103c5423e00580470c7e4f0c1e785c70206001493b81c703964d6c2b5939d05a61b1c35e866508fe0c1c2cd8209211e4d649aa90d8a11f07fc8475277808e002c44c863f27860f3c2e38453075a040c002927702624dac0ff92a126de08242cd86bd08fd4dbe35e847f089e00a4499849d127d4dae84283fb2101002e081800526d601cc038800b25f14dae002936b1fee4b1c0e5935b1fda1c7c7fe536b8206001494988a1038e072c9ad92fd05a6002c87c934303fe4d9c9b583fd20a643c487782af091e2e4a9b5d0eb222a416424582af17254d9e103839b04b14d86970935f8c164e4a710c44f0165387670e8e210b4d4d665b4849d16d94d0e84383fd2101002e45081cb25fa071c0c99343074e0ff403290871f4e42f482c82db01fe07fc0518035045e058499a800aa6ab0c7c1958b8ca6a307fc8435343914243ac97e935b0e3e43c287ec1ff20f5432e0ff907c9667116c96b479b80ca122c7cd90b526a6028c06d878b267a49c440e8603a5ae180c9814103a6aa432c0088b330206010c020800500de06340c4839b113248e42f1879b21f92cce03781031132432c0238011000a43740e08189031a0e6c3cd923883db3fc41f98fee8207432c023801100de00149a1935126aa06240c6839b26b2040ca1082f503da3fc40f7d0f91ff507b624590eb21e61c64864410383fa010c0208047005600140808f891fde3f9c22d92390b1e166c0f381f508f62cca080c48b090e12348758e1b1c3e3e8486d9053216e028c1d292b7045e018c40688110eb21e243c1810302024b0406c81ef03da0a2c146875ca6b34d5403790cb002206340c4839b000a011c020934300864d64555535d8eb220329acd2390b1e178c0fa8d4b043e2cd29abc75f01b54d5604b90caa68701bc9a153539f36116c85a535180de4a4a9a7d26328014d36863845b1f394d0e9499299a53243ac20490daa67f018c06d933d0f864e44711865721d54cce209840721c1432e037800521964a4c999809f268e06fc8668fed219217ac1fd848b1a9617fc35890d326734b24303533380de4a4c8658005013e4d1c0df88a1219a3fb486790c90bd6019432a848b25924c0a995d4010c5e00f443b927127b54c662a0855715594c3e9648814a60b195498152fda19e0ff486452f99fee0ff47f852f5a1e21c4487952df9fee10247f752c9a5de12a2963cff508263fda95ec8152573) (ReplayFast.packedGroup 6 0x1dfe22d803901460e945558aa9099a134c3bf90590176010c0f292ca95570e94051845b15522aaa56dc0f30bd63e749a68d42955720341dd4aa98f121d6406d80fd27dd29f621990da94bb21d4a0046a7a0fe439495790e287c307b47fe41ef87de423a081c5c108f10106117810300820e9486d40418146018c4ef810321b600e40204161a1d242ec7d2810380c6028c2459083257a207416c933d031607f406d40dd891e49fc33691128083135c406886d0eb24e4407e82d90319002e05180392201001e06e800500160584003807102063fa444d8ff1013e011c7f780411f1207bc9598ff683df01a432a84d7101a4b540f7930281bb001c03892b3000e01c444d81610016040c00280dd013e00ac023804100860f843534a55a5de12923c7d0cf1f3a0bcc86346a7a1d6436c7d084d708b6028c408878321fe02ea09bc1370221135e01c92b683db1b4499d40dd80e2226c04f8047008221ca003c10301ba001c9aa8ff102c2002c002929503da3fa21f0c48b03db0f8455541678c6e4f6a06ec00726aa05840058103000a059c24580dd03da41ea06ec10300160584003935502ce0194002848b01e6420c40e933d01ba07b60f683e19a92056c0ac8cf109ae2ee20f6c00509162aaa06ecf970146037414786b32115059e0029081216e059c0ff81ed034243a42bb86b327124dc45dc4007800e3fac7fb81031fd20584005800507c23fc407981671f121a9c3c5cffb0d6e4002353c26b1fda205440e88370d4e06540d08fe71fea42e4251845b28223fba353caad0a1a3fd485c84a8894f13cc9e143e180e60c247ff87191fda03cc9f2809f1f123f9c0238fef032a079c22d8a45017a2aa2003c00b25160584081800501e6001c245908121d642dc7d081ff02ce09ac86481ed032a068482990e900864f947d190ed21e218b485c84ab106a49c42ba9411099a0ee486d41ed94aa29f4103824d07362a520b3c1ed09ae129a003c00b01e64a2c0b08103000a1a9c030878b000e42f487e8f9b0caa028c8734007800a040c005816125161a9c60d80f30f162aac03090831036207440f9271267a4cd41f0878f01b6037c0018007014609340b38fa7271a06547c893e51f4615d4a088fad099a43dc31693da8f1f05840ac8d4887c301841f080db0146067c7ce478b80c23e840ff80a31556036c0ca81a10f12414c8748833008643b485c84a28d4f03cc945816102060014840907b1f2e019484180a3103a4cf441b80dd051e422c252845f0d5e4222289c4a50cfe114c28944a794ce307c0ac8b6487c34d44865826b21f907b65338c1f02b630020b0c00b000a05841f08feb00e2226c35381ec87c3040c0b08fe90f16002c00280670f1e4d547f881ed0cc218fc44284530f8615dc9ce8fff0bd2198c28a8ffb07c24bbc253478fa5f23fdc96f830926b63ffc3888ffc82c305843c788a180e24aca3c7c16100e2226c005800525321a9e023809e8ae30d54185416180160584945878b020600142bb85750bd24e242df857107e6122c35380f30d8e1af435985fd0b3611fc44290b503fe1e3a442c0470c7e0f3a3c7cb83051e448a353c48b175241ec023863f273a19841e7866308a6422c253828f10662214353457180161e2c0b0857702064e249458005210242dc0ff86b326e243bc1478b8282c34a2c00288a10206002c3c5816125fa15c49a1878f091619f487548138b3617f23c7c78f01e6204a3c7c1ff00c24a6405180db0f1e1ec42bb94110bd229740ca81e7044d15c60058005020603cc40980a30ae2122c9b886b721e915c69a181ff27be4cfa0b0d299008e027c00c88a12686018416d8adb04d603cc87593511026122c0cf80a301b61e3c99a816101fe29742798571029a17144454adba6860b6c9a1819f03fe298c26b8a4e93bf195c33090ea914342dc1fe90bc90273e9c1fe8fa08f17002c00288130f164b1c7fa935507f63fc2409cadb008e1fee038809e8f871994341478b8016040c945878a8f231e4441d478b800a4dac0ff806111421acc079937124ee028c06d933d103a1f0c3af83fb21764424330828f07c209540ad8a7e8ebf43a49ba81a1157a4e2452c400b81e6002a289c629079d14462458c1a89af0e6c103439f853e0442152c66527710806654815f190d04a6332938e814b0a84088400b8326040c002800b0ebe071c0e58d0d25161e2c6e88dcf1f123fbc7f48fe71fda3fc422d81e7014a3fdc94a8b351a8202f62e781f4814b01a40f380ff08b600e483e8655256e1444289880d1022204c96a87830f5e49e498180bb017a04a40938485014a0de426b82a50b1a1fec1cf820104491e2e081800b0ebe071c00281931a1a4a2c846878b1f42122c4ef478b800a040c005875f038e064c686928b0f160e948468061014600e422d89df0916414c87f80ff01761dfc3c187591022181630292d693bf27844f1809701262eea3c5d08d00c23e7c82890db014603fc01a81ff074e122c06d878b13be4aea880d35d256d43de0308f9f21c2436c051865503fe122c873d30321bb4efc06d508d9f2e420483f90f7014600e422d848b00ca02ec3bf878325aa20443014d0d9a1a4b7c9aa81ec9a1b4a2c5d480611a1a0fcc2458f9f20a2028c01a81e703fe036c3c5878f0f021ec405d849f044d343603090db1f4243fc01c845b0146)) (q (ReplayFast.packedGroup 6 0x72c003843300061e4c00280d5091601c41f890f901e6058c88b90e522423ebc317860708b601020b1c48b07aa21f49b3816310e5058600181050f26001406a848b00e205848869261210a4d9c0b1c1ff0a2a2f220b0c00300e2041487c80050f260354245800707e217ac0b093392241058606a8065000a122c1d3800707e21c5c9c1850b103a208c503933d013a03cc60d8788820b000c4508007000601c406a816108660014032848b074e0fc487c816321c2444c303881b103a208c938933d0209058e0388f1d00ca122c07986552606206c938878f0e32439426b8fae82c3058486691050e323c7488641619e3a423a082c3f1013a03cc3c48fa7183600e422d860481bb13ec1e940ad815a08d206ac00701aa037408290eb087243a2082c42b085a441206ec00701aa07bc001807107e2001406e90f901e64dc45548fa081bb01c41f8842b155603cc5548fa481ab001400380030a6a01c487c81eb020a03748759371086a2ea43cb80d5036a4322082c535000e19e406f843b076a07a206fc00301bb01c493e40d5800a4dd408290db21d200149ba905309a62af455c85bf0dfa166427f409581e63e22001c0031fd6001c1f88005012a3fd421c842b08663fdc7f88fef01e63e2426b880d25aa1e2c40a40d18e321c7c1f08ffe812b000c7f58007000a17ac04a8ff102c603447f680dd01aa3fa428681a1158e4e2452d8aa30686084c52480f3220503562f583f101e63e2406a8ff7086a3fbc22d9295031503560688fed0e2e03547ff40dd8cc20fc40c9809b037e07147f48fe70a1a0f7c40e881f106e4cd4429819b0ab60b6417284cd09a613547ff8fef1ffa192494d83d30cd6114c7fd84a081a31c8c9ac8ff6812b001c21680731fee1c5c9408ffe800700140038003085a034485b848b086a42d421c90bb07e217ac0f5809501e64d4c7cd80a300721e1c3cd904f03fa4c5c87e40d180c6001c001843508720fc400280d10916420c40d881d0f024cf406e90df01e63e94051803908b6036c05d82150315037600383f1000a1a9c06840d9a106207441b848b095103460038003085a1b1c87a4041903a20dc40d92710772128426685e90ae5000e003800501ba0104068848b00ca027400190bd217643f421990b5190e03cc7cd400380ca0014245800707e2420c40e933d01b2000c07987888007001c21983f1000a420c40e8837267a206c938806509160f5406f862f09ae03cc7cb81ff01b6000c9ed84cd0ae604062f484a881fb116496740dfa0fe03cc87b40d981e60f9a068c04101ba001c00281ef01fa018c068842b21d6386c70f90810202121c24680df03fe018c06c4101a10207fc0028c8701bf03cc7d040d1a20a43a484281ff00e62aac0798c871f49010606e800707e200140f680f30082122c032810101a242f41798f9a81a3001c1da8065000a122c1d3806f01e60fc411786612106206c40e882324e24cf41298c1b01a220ec06d80df00060a3c9678fab08b23ea43568fb08203040485d843321690406032848b07aa0e9c03780f307e208bc330908310362074411933d04a6306c08084331f3e03443af410182c22eec9b94041808203f685b842b217501060f783a5076a07b403783f1045e018c146842b21d63e844ef80a3007220ec00580410ec603f41358101031a432402182f910d24bd2146c063045e44147d290e9155620ea0f7c1ef085629f20f7d0e90842437a0f6c3f1038206fc88290bb26e6433438f865700c61c64885910d03da4424443828f21d20944210886d14ba437a06ec00707e2001429a828d03d20ed421d807303de037456d8005000e14d41da843b00e603cc06e83f100c61e4400280070a6a0ed421d807301e603741f8871715524a047d740dd891e037493f87170ce21dfa0f7c0070a6a0a340f483b5087601cc1f8800503de0fbc1dd8adb966a42f21f7c48f01ba49fc1f787170eff19b489043bb80c608bc07983b50efe1c8c38b883b15b603547d741ef800e14d414681e9076a10ec0df81ee851b001424583bb03d60a3483d850d19e3068455d4789a6a23e9c3afc0a301b51a9e841881d106e122c14543bb83d60a3485e87230e2e42cc06a90c2851b0014245800707e2420c40e8837051717ac25441eb813a001a0f4c535000e07a40f5843b21c201cc38b928121c907ae29a8007000a108487590810e2e1c740ff90f321e207b49b8809d0ebd07a60ab81e90842438439187170e3a1a9c86341e9a1d61c8c38b90c921e606fc06a418b902a4bbc251410789a60eea082d2431579034e01e80a308b6034a068d27100c608bc0fe818903164c5c07e82d904aa034495d81051f3e00f47c8410589ae00d482840d98146135c005880d1022041c08287890f060364960828d051607a40f5875c80170e94031822f0015321e051935709ad2eee03781bf01e63e9405180db03fa062498b80fd1776415a60dc06f01e63e9c05180db03fa062498b80fd20b22eee01a87649773170c3a5476380c608bc0fe80d70312062c07e82d90ec61f1c12a4ba98a6a001484081ff0ebd2d961ac930c966b03cc2f590b51f364d4c6a143bd80ce0ef2555c48f24fe19b488447919f4e4d44051845b0bd6036c3c884a29553135c22d8811106e12923bfc77f1f4d20ee1d280a309ae00e4554880c8f0f128c05d87871075) (q (ReplayFast.packedGroup 6 0x120c0838fdf009a012c02491c1223a41d4132826f0c76454c8c7866907ba1e5c81c90ad00b20bc404483ef0ee6479c93893db006a136490b922d08524d02083c2c1244200ac006800b1efe4acc8a98265223a014c02791c120ea041c8f386c9240a069c1e84107835e002c7bf805d020e0222210c66708521a0a0d7c00b1efe065c0d790ad274e485a083c77324e2109494b92050852116c0839216858300340058f7f04da09d41399153231e4474029804f0096470483a8fdf08220b048f3842110fa42b2210c00b1efe065c21042bfa452002c7bf82bf1fbe11f4241922104da10148a9939923cd120e0058f7f09061b248f383ff2409120e0058f7f273e1b248e0840b240911f60058f7f08fa120c91080bb223a09941379153231e1e5c0ce90ac8907002c7bf847d04da09d41399153231e4474241807b215a065c83a82c50481120e9c9860b048911f60058f7f08fa479c241922104da4e648a9448380163dfc05d911d04ca454c03f92b28583002c7bf826d058111f60058f7f08430f44902842101e240e2210c02d07dd0f4632c805f005a12241e8930287df01641f742bf80163dfc15f911d04ca454c139922104de463c0188797215a0f743349229272601fc8f382f12072002c7bf805901ee48141ff83ee85e3002c0ce8f7e857f002c7bf8421231e0afc8a9826d05e110860058f7f04ea0bc605d9220857f3b0475f82bb857e0914994860b0c1a0aec9c9801704b608d4178836c87df0f4430342bf857e09021f3c84926050f8696b92630cfd0f6601e82ab047d0ee603382db27210a9e291928a8517210442a42298c96091a0f6c58f0a59036e305929081b305b408840d380de06fc04f40bb8c820912051c1ed242d01862cc85f8806b134c9ed400b81f248140059153006a01c403091c108124acc910406180c2485c01a83f10016454c0388047276a027c91083fd26c2479c2b0889a80c300d41f883b8806b002c8a9833f245201c40769039006a479c303849110362074938883701e63f7c07c920525664e4c910860b09ae12948e08453008e0f3c219828b242d00d61ec80f9240a002c8a9867500e200d42f5878d242d00d6030907503ce03b481c92050016454c19f9229091e00d405180b500e21e1c229845b2382011c21083cd113641547128b368017018483a80ed2072036c153921701f203cc9028fdf0356079c2f580d923ce034c00590ad017607fc3c287b1044d034e076903901b603e490280f31fbe0a9c90b806120ea06ac0f385eb01b2479c00580bb0f0a1ec41148c2101a606fc198918e81a7291487d8aae8177018483a80f31fbe00d407690390146079c07c920501b6034c05d91c108a6011c1778885079a4474910905504ce2bc21edc6b7245d0a9e06d80ed20720a9c219842b086e10e48e091e7240a4884841881b24e2135c1ecc0f31fbd0a9e06d806120ea03e407992051fbe0a9c8c781cb05e648841ec8195215a4d1c92c80452382058c88e845b04ce30621ecd0751fbe079c5338a4504ce07cc88e83850777011412042a780c241d40d480f301b603b481c82f3244209ac4ac8a6712ae024c04b81c103c64edc85640db854e0fc406d92170773104c1fd922127e2479a06dc0db24420bce363922e81b70fc41fe840923ce4704039804726b6027c91681cb0e3e463a030c04300c2485c0e380db23ce01cc215809e81b7018490b804301da40e403280f901e648147ef848b05e60ee48a9833f01b6181c91443b980c2485c07c920505e603b481c848b01e63f7c032804301b6420a179c3fd07e648849c391c081b7028c40d881d24e24cf406d81ff215a4d1c92c84392382135c910406181da40e40218061215a06e417991e701f248142f583fb09160ee48a9833f267248a21dcc48b07f64c3a179c06f0a6a03e407992051fbe17ac04f800ba40a03b481c83f1084210b48e0922109ae116c005881122a620dc19f84a3091e48a2030c061054f03e49024061854e4884076903903fe03cc7ef80a300c2479c03993d280c301841fd848b0a1a43741ed42a781da40e40ff80610a6a104c0798fdf01460a9c8f3848b0caa439a153c49701da01cc15382c18582454a153c073054e108400542a78496055c9f282a7231d0ba693c87b8854f0c1c58b428d8e3e48b20f7c13b070a173c91a400ba42e07bc81c809d238248140798fdf02c6002c22d84d714d220443c192c1043a302a0f7c26704d644748c792bf03db1c7491641eb87e21074a0091c083d3195c136825083171dcc3b8929d10da08fc968825127220de4153827b072a0d4c3f882e882c711f42c98482820f00f408340df8caa0ff4981881d25aa20dc43a851281a304242679316812b4d3c26b404189de139a003c6732561000e0208003000a037c7f881eb03163fa40038ff50a1a0cfc7fd8cf0800f001400380030082037c7f881eb03163fa403883f108723fdc32a80951fda1e4c7ff851526ce0cfc7fd8163157608645e440958082001c2198fef000a037c7f8818b1fd201a41f880d11ff6058404a40d1887203447fb418b8082001c002800301be3fc40c58ff508723fdca108fff00e21c6443e8fec83170fc4a108fff0a1617ac32e833f02c73fec96483d882c300e422d84a5106a20cc93892d50c05041608492a881ab0a741664041800601c4959810502c2) (ReplayFast.packedGroup 6 0x1df44534abba4a21d0a55cc80107412abe3b788469557086c6ab4aa9853229f6373887894cf0e8492387448c0b18142314a5d8892118a52dc157039d21e61be8878949319241e74a45a4a220d2503c4c70221277e423876f05712566404889692af1d5443ec4bf0bfd21e615b87e911461d0a439c4c50a5521a612682e690a7410423f48498dbe1b84669483b914e21142f648358b6a202a419c5e32479208e99082848f7319c499b47b18f46202a3cdc0b503e11e462da878f8dbe1d0a3c6c6df0f7d1e2e1da811309fd05260a492348f13210426d4787876e14e48d947858b3213f23c1c29927c11e061bc85b301721dfe09181f08ec719a412d475f8ed2228a353c67107d518163fe88a68c07192c121455b914614c63b4872e8a3f11442d3451389ea1be2286c04f048113ee3488fe089df190412144ed8b8a4c32273c07d2525133e26784e700d601a478344e7899e3cac0338f0a899f016c02e805f212112a60dc9316894f1904252c045048910b62169354891b198412844718986136a235c07527d206421dfc079077d059e26c8166884b064c1a1441b80ee43e21edc04b04890bce326805304890b0632682c0851b01341e641eb883a129a0d7c64d00a60f4a095c655080a00c4318828c820f08d41b640df80660232005c3db0015028e30e860d0df5002e17992212452041c06f81af223a18c4328867f025642b406f80a31fbe48a417992210ca2041c0058f7f10f64d240f5903900ea10940058f7f020e028c7ef80df083500b6016808a83d700b402c808a835f11c490b846b269221ec06f80a31fbe48a417992210ca2041c0058f7f280219fc24691c10c5218b49028053245a06bc27891e703d64f0a238c4a908d704ac85680df01463f7c91482f324421944083800b1efe11ac02b842580ba017c8a9800123ce11c4902809523821094291841d113511c633a800b1efe1f24212446b81be002c7bf80a31fbe00b4083808a8257037c0058f7f01463f7c016810700b611ac238911d00163dfc02d80df01463f7c91482f3244219440838773269249c443d812b240a06bc15d84d723ce18a431691c1245a014c252918f0e46485c0f584f127851296238911d05e648843b9927101463f7c095920509ae4704029800b1efe48a408380df00b60aec316922d0c521292095c471223a04ac90b84a9899e12a48e044cf8ee649c406f800b1efe028c7ef802d05e6488431780350a6241d491682cb809e0b2c11444a985e6488432680530e461c748c7922d094b0b1c123448d81be48a417992210ca2041c33f94010c5218b48e0922d085e13c4160c053278504ae3b892d510da002c7bf805b01be028c7ef8107245203c481c86070582479c8a9812b08464a32238c00b1efe016c06f80a31fbe48a41799221020e18c415d446b833a023220dc02d07a321ec9a4808a857700b4328828da6f2022a06fc2f324420aec85680df223a18c414640df80163dfc15d90ad00b6028c7ef83f105e6488420b9205080a479c20c92170822470401681071d823afc32682ef00a611ac23893c301be13cc83a8197010e4a4c3b8886d02550aee179922100163dfc20b9205080a479c20c87f9242d0a360518fdf00163dfc016810700b60a340ce8086851b002c7bf82f3244210448e08419242e10148f38417240a0fc40518fdf005a041c7608ebf0ee61dc494e886d047e04ac14682bb01be11ac948860b0c2a4c0215dc47109da0f2c407864920ea0ac4916412b85e64884914800b1efe01fc03c812a851b002c7bf82f3244210148f383f1252504ae8a981e92071037e28f851d0b4d028e1799221020e002c7bf80a307e2105c2028419082248148f392172382013423a841b05de0f34314860b0c92447426684f30f9248b40189075215a0ac40cb80ff025608fa051c00b1efe028c02c83d08147028c1799221051a447431880df24521944083800b26f63dfa051c2f324420a3488e86312452194408380a326f20aea051c0a323ce002c7bf805b00ba42b48a981b3242e148c97542bb81be041c005808b1efd0a3606f810700163dfc074903900b2022c074903900163dfc02c804b05e64884914877110da0a348a981e9851e07a206fd22905e6488405191e700163dfc01991c100624474326841b240a00bc83a802b0ca2041c06f922d0c5a0aec33f848f10f640e49a480ab00f20004952819d0919106e20d80a685770bcc910802b00163dfc018911d00664704017907501be48b431680a323ce48a432881070cfe21e441b84a50952114c177841d0bd6485a06fc64d0596091a051d22905e64884328810700163dfc1ea805f05764c0c976881d005600c4019802f106e44748e090750146193490283e7094a037c3168453088648b427a83d285771244244903901d64812146c2f324423b0475f82450576192c146918e894713cc40740a385e648840058f7f006200cc017911d238241d43268475014e0f4c21784fb01450f9e328848907cd1286028936e814f0134053448d821242b2243c2c5048d10c61568430890701f494b447d8c764b5a160c65b005a0b02218c639047d0ba631d8b32835f00b40d7412b85d204aa212c1b3242d0fbe31f84310d050f46074903885e3196c02e82c1851e022c97b8250857f19640d7c48925d9041e914800b1efe0afc01582c12442))))) (q (q (q (ReplayFast.packedGroup 6 0x4bde97b8f1d06094c0e2d0859509fd4c061648faca5fb17447d682c90ea54a6e94d8c13063e0cd454c52f987ee3d5a97bc29d06014bd6105807524714b469688f36a5e3397475c82711c614bbe339807727254bb63328706a5d744c479b826f21894b7e037818c84b7096c9e7825900f614ba968cf2704ce3dea0c0c18104114b3e14f810905994b361bb8742a5931a2c14352c78d360552960c1c3041549de11b9276a57f11848ae4b178b1e2c5a1f4c16f07d105a60b48a06a56f1fbc3ed824d062e4ada95ec561098a4cb295bc86925630d341484c1b8782306a957c6f505a14aa6099814500514a9637a82d2a5370ccc18d8a98a52f0cc418d8c06a52b0f040b1528d89b24caa5c3c39107262e1a940c12f005149f616782d124f7013c12252798b7216f459f5277853e00a2930c7a30e8d496e36b82d4a4ab012c05d525187220e3c6455249809a0f4a921c01f031948be0388258a45b0f0423c52178b96485a914c7d71ffd05261c28148a443167c23c511d8ffa1f62876c38524690aee20b82ba82c30fcc0b042ed87ee0bb21f3c3fd07cd438e32b90e28163077405850b980ba42e285bc403216d37462d58dd0812b102404a40c3801e030a31cc63922393fc602f90ec8ddf13147f842e989361bba095c273025507a602e81e8806f00dc1744035807a00d20edc555263102a60ed80a888fb00fc23e448d80d61232845c64b21154866207939482cf00f40b344a980de12a26a4c3811a9105262e58148800f149400341eb80a207aa433c06910cd40e61bb92489137486438887190e2e460206ec64901b922162e89038886b10d4442424980fe226a029c0530491485e91a930d01564a126e0c0c91f5536fe6e08dbf0b4d48161c281f6a3cf11242d9858ca38305c41cd8300a36748e45554ac786ee1e42275c05109d62b1a8c7c5cf2619454e3868e9e9a9701147c842ed806618bc32a82ed011a1dcc3b8927125aa4f6c29d90c685db1954019862f0aa6151c6a593da85d70bb41a382ea84c30984105476b8bb6130c3b5851881bb014406e512180de04240dc818ca23b0ac411f511785461be21f3c06b07cd444e26c82b117ed09469788250a21b084c68e488780d6221a884c03f0c764b42880c5330bfa15da87fc01d260d39e61ec81ad26961eea51fc221043628fa732c2151485397e72f83f9081639e272fce5f07fe39921ecc63b07b143f631792d6a1ef012c7c850f3809e3e42878c0e501f543be33e8aaa939b2734109821b1229273647f82151399250e49588ef0442250a446c66527390806147849104022e0a32fc65f111910be324842ea1db0fe498150eb8ade159499b50e7a1ce2eb41088a9ea1cf08741098a58a1cb00340724ccf999e4b5a5dfc21517552cee68b8b3b04262efa871c62b04da19fa870c07701c92db66098afb04262db286fc5bd07061d1286ec9331382086c50450db91c224541088942a19306b41558a8a885f10bc86450cb98c22c0410a8b74a19313c41e5412b80be04aa863c05f07bd430e17b8706a16f017c13790b6a17309a485bc1b7011942d649f8213139142b61478c9ca123185434e508f85ba2fba3dac7b5010d365e1f98d96830f0bd40c3508d8a420c12845c2c7048502c62e580b10156169c1ae930ca11349940248fac8dd305f40c0802887c712bc34d85cd098a157c1e083e309fa11343744c1b898a157c27f46ef8b5a306a375c6eb0dde189a842c39b0bca060c10550838baa34e2840c6170c161bea34cd2650ba20e2491a804907a64c4c34c8752a0ff111421e866724fd41f61cd8171040d213e2f2817304111dae24a876b109d41ee2f28173041541d61cd817f040d0f8e34083e308753fc62b08ff0a0b317645db5057a3463d941fc91cca0a7086c45b5051881610247bd504fa3563d5420b91bc95572ef468a821715562ac281cc3890e9d3e8e261853d09bd2aae5de8fa3155634526a1c5d11a853eb62e88fac9fff0dcc6e74ffd9e46444413690be9ff7228c3f48f9a9fd317447f44fab827a41527cbc3851f2d216e2d6883b10b53e8e5de8fa31f5634527fac4c30fed3f9e96684ca9f572ef459c85c5097e3e9c7f781d91fea31a466b8d5506e617747d583891f5a3f9c0fb81131a8e354c2d986e5098614ec26f883d108e1dbc15b834f0fee11246a64fab9ab231a41b98fab1feb3fbc92a4ff1827a13fa7f7c5c524893fa609d8fac9fcf2ce47efc0c924c93eb61c492349f572ef41c983a110021e8c3c885c5097e3eac2fc85991aa604f428084ff03ea013432480c9079d3eae2b58d529f5303240fa4fa78bc215942fc4fa58d2249227d1c2131a29354637086e51aa1096e339825a9f4316bc4054f9d80ee09625d4cba911453e6e1bc823b06560ae27cbc13b03e53e4632382449f13224c3df4f7f80f60962795c64704853c2e12682909e0f352492d81f09d83119c2c285ec9d7f0d3415a4e1f8b56152c2f64e1b8c96191c3a9458b856e1f943f593e1105a162c26f4dd18a96137a6e7c27b050d352634885b90e8d350e1c492729a1b16e442d4cf1871207da643c3a1068e0ada610c11309b9306e2248466979317842fe4bbb8ede225a5d4c84109bd2cde447872c966b03b40594b33896a17042fc4b178b3611fa578c841088e136c1da847a88ab115426d4adb88f62b1e32293c2957b) (ReplayFast.packedGroup 6 0x3922455ca3f11562b8c10b821116592b8e5d9821d15c5517e72e87191da5510e29184e6a87f510ca1f545da8ba0ff42048e62a8bb39ec1fb8e66a87f50fc727545b8e4639f2a2cc64b0de9515e558821d16715156725806b1c65514e2fc870ca8a319b4354544f8e321c5c72742a788560a9aa26c60b0e09512e33586a8a8931ce439b8231075a193431354478e323b1aa22c71f1d79510e39187171cb551063888e58a87f1c64755543d9cfe39ac1fc8da08c5b18bc3168e70999f11643198ccf09551a5634282810d2950ee162932884a3195c128543984162aaaa1ac0330c664f6a114c2c70451141e03780430a0d50cea1994351ec150de140828f12c14bae975826904c63c9a4aac95523aa467c20391dca86b467c20791dca86750cc7b983f9236950ce1fa84031ea925564aa91b507e647da4aac3d507f650ca4a9c0c902c525464a98955061e254297fc66125fd50ce8d583f523a93c8ea198f231e82098c7995433a86609bc13490bea8674344132912a913f17140fd47438b7e157444f445791264b321a2c54b0dbe16e439984c30baa387c43088630eee1e8c26d87430e7e0d1422b87f6a8630c3c1d053b38cce4cda5d4c8350dce2ea228dc5dd0a350bb602f82eca16f00c485b40c383ba030a263c375098d0e5e1cb93b282d304c40b452798b5e49e231cc03b0c7150be0188004831700ec0c54fa587023e92068c07501a150b6a1688ef043e22daa16c215043222c2a15c523282950a61c8838f1919509e10c892aa84b4fd473294239e9a10247b7541f87021d0a9dcc223116544a610d93b8898f0dfc2635105a20a44a2a0ec017001a0332a0dc705060d036609780d8a83317642ea8bd8a82f19241e9541580fa0fb2797c6750c4d11de23b8f2ea82709cc132913aa7ef3d349fb8f6ea81f0d7c91c540d86be0d5416754058ba21d4a263c38318c504de2638136a80710448d053ff8766188c30c87070a514aa69549234a7fb155461253fb8766188c30c87070a654fd69fa91ad07f2475a9fbc3f71eb14fd6202841123314fce2d685ab1a3131361c88c4ca7e3191c34e40d9899203629f7c2ef0796203c32482d2a6cb190c9b2869ca4fb49f430b86f4a7db18f432082cea5fb0e1c97e53eb8b5e16ac69853e980a20b4a9f1d3e31542150c69653e38a9a14dc5514d73a7c62b0c2a18d72a7c7153429b8ac8a7bf1c0c85353dd8b6216b42d58b3ca7af15042a58bd0a7a716b42d589f4a57f15042a58d74a50307743ab870d0ba2169a379c4ff0a021bcc1e742618ce650841305249879e004c3134d118aaa344214fc0c7005104de14f813681b30a7c06c50918c1642428a2c36506b24d4a529ca530436088456851299252085447d51058436088447650cfa57e45ca529ca5316c542f602492809ccb472c8f784051ec52efe7328bbf164d399610d822115b9294e10a8aee947f28fc7328a3f14a6087c56c4a3f844628fa732c2191cc942ee32283ca9e5f19149244d0f86be0d5416a4b619a1e0cc418d8b60960b0dd41b9837716093c862ab85410a962b02531ca630636299278ccf2121663cbc13382731e3142ce790827504d63c62797cf1b04da42ca790cf211e5e098c1378f189e5f44a41328f3e9e43433c85e82691e413c7e8828f1f04ce09cc7974f1f9e3e09b485d5105a20a3dbc1329144a79b192437a53cb8a82152c69653c7853e4f1a9e4c6df1f114f1e0978110a78b0dcc1bb897aa783127c42d53bf8bb21fda9dec6170c161bd29ddc67d0e5d463e064918ea773086446242e7871e0b9a687cb63063e2e72490c931124234344a448698aaa152c687461d872a21a211ac61d04694ede2d785ad0b563582999c59102214abe99992ae8a2f20c428b53b58baa145a921c01724854ece2ee815f04054ec631186110df54eae1798f2b27534ca40b150138c961bda377c5cb0ddd39e60198e78a007400c7f6826720254e9691e83428eff0dec2db877e8197173c09c80caa48f491c96d53a384ce3d929d0c0b524c90ade1b882b68197032c0fa539d86ee1d1236ac6710da94e6e08f8fa2a72b09ec1bc8352a6d3185c9b4538d9f5a42240a842a98fa60d4c1548284a7171c0c29d872899930f2402a446d8b8e169c23685048f070e543c14cc1a7163304664538b864e0c54676538785320ad243cc6e70b6a047c43c53858cae4e429bec69b0e951b8e34586d70ea51b7636e86e30c114dee09186e5056d4de63338626a383130c26e4cc1863633023b2c11702421d92794d07d02e23ca48e05295895e4a5253ec5bd024629f29bbc60b0ded4dd6139918ca6e7493c15a53718c7a1bda114c04b04514dbe025804905994dae68493678e0635f29b0c37305094d76318823ea6b34b2c9a653578e1246529aac3870de217243a95353a69a0114166535184d63cda3a0c49122d109fe13f8740a69f190431e82d2a5070f049415321a6421d029a6c2cd266609129a5c4c50abe171c1e084fc82ff05fc0bd8028a6873424622824d19754c069808884a4bb1b643ad46d18da2497437a533f8992169a99ec5b50dbe02d4996533ba6660f6c1665339913a1e42999c2cd0c960b42996c381050e4c843a3531987021e4298bc5cd0d361d4a987c27b05054c1e33887068a371c0c261853b02be146a977c6730e0d3ca697783049e333ca478c82711e61)) (q (ReplayFast.packedGroup 6 0x51247248df3184a10dc6ca805f005e51560d6808ca8930b2c32582010e6e1cd437a84cd27b6521401e80391b1203d46d94e5b8b4616742ca85a10d865122703d4c30caa092c10094c50cfe001e165864b0caa092ca5d82010e6e1cd4a688e5b1c9237c401e86f5099a4f6c40692d528aa001c9fc8e070a1201a41ef54558caa0f54100836306ce515471983df04da14246c894bf8e1252fc18054d1840216741b1827504d653346c794cf886e52fca1c54cd8596192c10087390e6e1cd411880f91b56362400386730dea4fe46c586270abe15840cc88cca98b080472c867f0c5b09d4a65424ba9761b24100901304963ad476586550c5a430c72194c510ea19fc13694cb81f236a2a62d0c31c8601ac32a873710da4b541ef85090e0a1c2433582d91d8a388c303826d1bd203b46d4424ba97652bca6290130d92080412594c9298e37eaa64ce6b0c6e430c71e806b0cc208bc1d385950e6a168408984d902ce1414406886d25aa532497f88150cd61424759870905b20954350925d1af1092e861824b0d96391a861c7370ce6430a125c6cb0496404c3168655040216542d094c70a0a52e497f85090e120b64a658e2304da5334a67948f24e221dca5e8437039615d2a67c0f91b29533607c8d88a97352e440d54cb8f8252e693894b8a9931cdc38287070a120bdc97f8e3ca98f0b1428654bda97a19faa62c6cb1d5d512675183db2891530e7538b358c962cd2a5dd4bb0d9251caa5dc6c90d9652eaa60d4ad1cd552fe0228437268d52f66d7826d1c8d52ee37f94b72026517aa5ccecf1cee523c7024487809e121aa5bceb9294f1c44767409184d2024259ac7370e6a0b2c59a544988c236fa59ad3030de908061f88201166a529c1779449296a1b14a3654b5a96a0ffc1fc8e66a96b36741f98d94a89308041f894a705de512459a8d991cc6102c73d94ab8d8a3a2aa53c2f3166a528c2d185950d86495424054a38b46165423d90f708f12cd659a820128920bcca1e546f8e2236aa974d46f1b320fdc6ca4e09a5d236742028e7a966b080459a840507ee529a59ad4490402366420882f31cc508061b18b3500da1674037820f00e251241f883670b4203e4a5182f3295219043e186b3061614cc70483f31bbe38e470582011d2538261b1859d041e38d46ec8e09040239baa54d45d2955528e07c9449094a1904326945d1cfd2cd6022944907e2027c59a83ad0c22186412380f907e20d741b394a328ba52a49a094b39cfe52ae73583f31d1d2cd61f88045013e0da42d1835d06ce52aca5a8b35296e52cc0294b358b460da41f88045295652d404f944906ba0d9ca5193e703962cd499d8240966b168c1b48b35295552d607a80ef016552ae02283f106ce16841188029296a52aaa5bd44905e6528aa58c41307f639faa55d44907e2168c2ca8d4b01f203cc23f82ef2947528ca558e7d07e63a32a55c40707ea39eaa51ce631cce0fec734544987e20da42d1859506ce168411883af29465124a55804500e652c46a580f901e603b423f80b305de00a4a3294b5a68e4f9c08854b3a6b652a2a58d37929615126a519379289252c61798e6aa893528c20b841909e35224a2494b10e321c4427890131d321b2c76754b18b3a0ebc11885950e72168c1b5864d0daa3a74a57c6cb1da5522639b8e69295a522473954ad8e321c4472490131ce152aea5194a785e63652a51d4a30822529c20484a51b3a1b2c6d754a9a7ce072c16854a7a94610242068411076a0fc432582531b3a519474c804500e6027c0e594a58e3e3932129c64b0c8e182c31783a505ae036c02b807d00fe01cc6c58d8f1b3e368c6d48d870cae1ae46d28685051e094ca4a8daa84a708bc36782e50c12094c12a54a3a6f20fc4a518da100e6036c9bc94a3094a36829bcc2310c824de2a51c40f08160fc47478ea1292a3adc3fc8e0f29464f3c71e82e50d7203c46f08e3d1d660a3c64654a3a92a0d8c1b3936306151ef639b86710f7942369e7908d0491528635a8e8aa93f016c0d180dea93b39447248e59251a37c2a4dc4452521526601980fc9e5f1ce439b83af1e5d525e38d8ea0a92714949fcc73727f13916a498e3b2026390ca4a87111c89525639b9488a9270ebc39c85a306d616742ca82310e2e391436a864b0e3a390aa48c52325254c1e39b9306a91f0fdc0b3548da02636a2a45cd9d0826367aa44c6710a421c12a43ce710e3a39a2a42c62f08224a9aa41c71d1cf95206388800aa8ff1044733547d8e223b1aa28c73928a1404e39b8735202551ee39b87351d0e1c447429013858e404a95cc7370e0a1c1c28482d925724bfa9bcc7390e6e0ebc9bc5479821206f40c654778e72168c1b5859d0b2a39cc73183af0da9513e39b87350de913c639a8711289e396427893bca8eb118496b54738d963ae2a38c4f10de9037e20880dea8cf01741d787390e6e08c4a2486270c9651c4a33870f0a421cdc2ce85a10e0e14b2a38d4710e6e383c75b8e6b1d6a068c3878033011a14843b98ea124e24862a38c73728e23adc735870f081e148475054718e6e10642088e730f7a39a2a37c4050822398aa36ce7707f236ba976c73725d95196a328e6908123a32a35ce4f0802392aa34c4f50de95106a208e5b28cf1c7c76554418e325102a32c40d0826399aa31ce9d28c31c647264ae38e32) (ReplayFast.packedGroup 6 0xf6c21b8dc508b610ec6a04437891203f400394a3086d106e24480fd000e528c20d843788b2357220dc48901fa001ca5183d504023ac420d864b1d7a10dc6e2845b09ae3504406843f25aa20543ca8e3e886f080439b859d06c61c4438e800b1d461c1438680e90ac646ca20dc7390e6e08c41ed86271b8a116c4f741018912190410087390e6e08c412f845908b6206c87b8c2681fb040473580fd1cda1aec73b40fd800e399c20d8e6f091203f220dc1010d6639aa07ec1011cd619040038e672946080439c8737046203f412fcd4113de121a080c0071cce080420d825f1bb2092c40e883702010bb639c873527e104061008e7702021c3212fc03d04be392413a82ec84bf00f40768d9504da38d403b825f086d106e0038e67007a12242458e6f1bb2106c71a826d05db03b46ca42d18d5239ba125c06509164c1201ec03d049636e487b8cd31cd9092e01e824b1be6013c0038e6729463e44736845f1cee1adc1768e6e8497001c01e8e6706ba1654089824b1cda43dc6dc81fb05a239bc24481e715e90b463568e7684970804612803d049639ac32a8201000e0f5421f82d10c16192c2208e730d024ae471a46819ce239ac08987930e3e5272220c03d04965302168c24b007a39ac1688437a95a39ca168c03d049639ac31580071cce1ce439b823105a2189c339866b1c6a0f9c73742d1800e00f473394a301fa256a125c007007a190473394a3185e03f622f83db1b7100f600394a305a21a0407e864105a218cc125803d0226001c1008231086e513c266930327b6404c40688171c9a4b543bd84411b3a011421c93470f86382c4338e9c8883017ca2a443782261ce439b85950b42141474c8fa309b2257424340fd85a2092c01e8113000e528c10085950b4210dc32585050882195407e928d1d3103f607e92630e4911067478eb508b21364614443785a218cc125803d000e080439b87350882195433f932b10ee133426c927101fa10da220c2d1000e528c1ea82011d1e116460c843b894a10fa168c24b000e080439b873505a23a44323862d1d1e195499584cd09b210de37a8e9885a30b4459a824b02260b44981800707aa080421b86790876307426984d91d4d10de125811305a24c0c00394a307aa080421b8c2d09b230744ae843b0d562132168c24b000e528c10082d10882360c21b8c2d09b230744ae86ab109a3ac2355c7390e6e08c487b8647090e370a21bc45b1852136475e84370d563ad26c1c655012a092c16884410caa08049468c2c88831cdc39a945885a3001ca518201185e30942b48c45093630da125c00729460b44125845b185d092e168824b000e528c34084408e4b1954a004441a98e0b2c61687251b0643dc2204d839ca61c7c7584c2d9d7a43dc6e44725809e1c94340c459185d121e340862685a3092c16580070b42165416884fd294608042438e91185a36f4669c0f31b0530b62308c190ad2454a168c24b0596001ca5183d504021cd41688e9919a64fe46de8c2d087e381a616c2cb1d321cd43168c2d1d214fe600390f71b063a427d1c7351c0f30746d9c6df1845360e00394a307aa080439a83db0c8210fc6118c1917cb1a445f24cd385a2001c66980f31b79334e16880072946092c2438e9105963a6439a8c2d88c230b436f8c288e6300e4a3a448785963a6432384871c9a18b438f8e8e8c5b1aec74f42d184960b4422c845b0e6218b2613c6bb1b992136320881b87b63712398c04f0e4b19041ed8f911b8918b622d84590596531c22082cb21ee394ca228eb0888336dc6e4871f1b850a2e261828b1f4510de76282ed8912309a168c00705a1092e0038df704960b46a518c2e8497116422d8dfd21ee36ca003c0070a6a2cd416880070a6a521c00385350b42165427e82d104961b241ea820105da10dc26894ca80131c7400442d18496001c29a86c907aa08042ca85a11cd60b4427e8eb509a210de60e80f908810b4600385351669092e364824b1cd6001c29a83d501f2110410085950e6a168459a84fd1d6a354439084d10e26334c7288eb7058a53246fd424b81f2001c29a83d50e6e16742d0871d0e2e2cd46d48ecb04da2254721416581ea4c32004c7231cb1001e0048007049600be365871f1cb90026a5d86c91d6e3a8473580070496080439b859d06c600bc30586470e0a1c1c75885090a4a0b6470780091b4210dca1c400980121ae475940099ca2068c01980690c6e0e9c10086590d0a0f7c40d881f104249c499a93db02ca002436d8856805f52ec3648eb70496001c93d8e511cd61b5c39c873706ba16541b385a104620b442828dfb048e0abc26c8015008a2fdc3138da10ce609a471e4007849652ec36482010e6e0d8c39a8367000e39ac7508e511d6a3adc32582cb1bf61bd401e84cd005e3ac431993db101a4b5431687251c7a09a497f8da10a1252fa392c7350c961cdc37a82010e7208c433993f9299a189c2b0855f035a2332316c0070d923ad439a864b297600bc75882cb1cd6168c1ae859507b6370c24081fb08c230b457987250ebe1efa017c6bf1d71001e003862f0c5639b435f8e76800f092ca5d82010e6216741b18e0710ee21d443d927125aa4d24a6180071cb2360c738862d005e533c6d4402f8caa00cc953949f218e3fc496b84c30bb611242d9884c800f092c10082cb000e))) (q (q (ReplayFast.packedGroup 6 0xe422c835d0b3a0d8c2ca930d199e03b491c8bbe8453123c6ed4161805e125c0b04059805e125ca518059045209141768da2848b0914017849729462cd4129871d05da3af2129c3af0e72168c1b5859d0b2a08c47518ea70c8e1c4436a8eaa848b0114100859d06c610ac9a394388453016401784972946037e1768eb080b30ebc01784972946080439c87370b2a1684118805901be08a47358eb308b219b4313864b1d6a091475084fd09a23a8424b859d0b2a17e42f58d5e848b16741b18252845308042ce8363045239bc12982310e6e1ce41d7866d0c4e192ca43422980e601141b18367046209149e78f2f0c96097c87c82291d89097e039842b03f2027c9a381cb060909160178459008a125ca518201048a390412f8ea501e6371c01c85eb199d097e039842b1832027c13581cb1ca9091611887370e720ebc33686270c9608042ce8363048a094e21583bf2365091612286b71d5d091638e86b71d9d037e02c83af0e721cdc1188da11b4a19b4313864b00cb36a4388871d1b5652546cf4059805e1a1402c8da11b2a18ac328845900ca361404a84d7101a2044440869301be4e646c740df9b2a0e94117826b0eb6364436c948c80cb00bc6ca8459092e528c1ed80e90c16192c6c38da9091e1c746cf806524fe01fc8568d8e80cb1484a374059894a182c1f5802f092e1a7c345859d0b2a1cd421586cd0bf21d5a017c02f00ca001c02c80df1cfd03f632786630cca19a47418e871c6e1a14367822f0eb5037e00394aa80b300bc9bc947300c900be032802f00b239bc35a8e7680b300bc0328059000e03f41228d991c96037ca2d40fd81fa09161228da50d6a36ba122c2010b3a0d8c21380ef236503f680980071b323a14a4180df840216741b194ce80b300bc0328059000e52847414059805e019407e820100b2404c35c80df1d8908a638e8ea481bf1cd406f8e4104da438c38e88771d4a49c42118db32869037e9e782f728f90166017806501be1ae4211867904020d8c1b38e5504ea01643e4908d060238447208c0105be519a06fc02f00ca1ae475287231ca901663389446805f019412f822901f2194407e82010e6a094c20d9271005e016429a8423087609d461184f100662f9487e405981fa18ac00382010462110413a867f10ea21ec436934900b239c43258f2f28ee024471a40598c560804019873121fa0164753864b1cb50166100803304ea06dc38590b901be01641228dc901d237a2122c2310c960b2c12244419c92393c72c870b059637c2017c06504be00ba21dc0fd0c5608042ce83631c921cc46db80e92365106e328862b040208c443b867f21c609d47198f2f0c96396438e93630846393a129c0fd0c5608046c8825310ee19fc38f87190e4636a4a688d9e84a7365407e862b040249c43988d8507b61c8c129425f845203e407e862b040210ec43b887524e221b4809825f083636546d4873102ce3614a1d8d888837404c93880fd0c56080420d81e91c6a390c39881671b6a50ec6f7441b81fa49c432886850c560804220822f04da01749c882d90835110671a8dd30e6203a46da441ba4e203f431582010836404c9838e731d960e94a1a86db10dd10ee80983af01fa080439c85a306d616742ca8231083610ec38e94af0daa52548618e3b21c6094ca44443b9b523b2c87190c31c85106e80986790d9652da114c0f901fa18ac00382011cc6366420d822924e221dc8718e37218651ea114c2010e6236ec11493291d0a0b140b38df48837194431582011c9609d4a00887710f649c49a487311b7603a46ed80590362037a12fc59d0b4219d49e7807f28160bdc948927f084614b2129cd9f0846094a122cf2f1bdd040675e8711292a002a07ec6c30d963b0a032c0071cf64de4747803d000e39ec9bc8e8f075e1ce42d1836b0b3a1654118864b0daa404ca31403d9d321c4438e8e9d292a3a32003c007007a03f403281011d1e091474c825f1b7a4ca420d82c51bee523c40692d5040203a46ef86071d261adc74f441b9c9a09d40798d9c84bf001ca51803d01fa01940808e8f048a3a641768e910caa0e9c100825f0a1a0b14a52425f8c5e1cc494f84611d32165439a85a11bee141426c8c6d13e2358434686d910ad091632582452116011472682751b39040600380650c5a190403280fd000e080439c873704623a440808e930cb21a1412f86270cca19a474e8e39083649546de441b845e18cc1d38731101a4b543ad870125fd097e03280071d2203f432094a307b636f42308a048203019400386b11d3d019608086b3020203f4032845908b600f400394a304021ce417686b7086e3ac46e28e3f07b603a413593290c96378c72982c52972092a032c1010d6e0194080803d04021ce421b8eb90836097c0748db504da03b46c2425f9ba636c413680f31b0d019608086b71d721ce4080843701fa019426b927110ee097a21bc66f0d51097e07e862f0caa08046f580ed29790586a5182ec80cb019424581608203001ca51810104be0bb475d425f8202001c07e94a30402116412f84370d8e3b2221bc3d5087e351a12fc0fd08b2040400394a30402168c2ce85950b42097c75980ed1bca106e2458a550495097e10087390e6e08c4320825f091603b46f34101800e528c1768007294603f41ea810109120804366841b0c16) (ReplayFast.packedGroup 6 0x173426888d089fb087c27d85cd0dbe28ba27dc979002a008c4fd84d1819a02e47ca4497875a41a430f86110be2170c2e090730d3a41dc22c86df13fd0e8e1d690690c3e184446c821f143217c42e185c120e61a744fa845920ed095630f8611002a008c24b81e704aa136446c8975043e28642e185c10d3a287c4fa80cd09f5095624b81e7002a0eb40118fc9019a17042e68255043e0e8c46c44978c3e18441d68911116223d426c88ff044624542e185c1122e1a74483869123850e8e36f88e486d702e445e42559432047447040fd84aa49341b580fd03ba077c2fa84bf0bf90dae1d68e7503ba077c1d984d709fa3ab4268893d1222085450c40fd875a09549268e75075e3a240ee81df06d6071c6d683f901fa15bc555436b875a39d40ee81df0766380c28284d91222271c109893c85e31b844cf425586ce0d7400382f104aa0dac1d180071c620eb473b83b31c0a141424b43a3800e38c40e48e5d055a26aa1b5c2d503920b3a12ac2550e6a1b7c51e425585e228941d68e77000e38c401f8637075e3a2c1ae83670c32009c00e86230766141412a82a3059e0dac1f8855f01be1c1440688171da64b543b38867047e384ca5b818d05ea10e472382651b5d0dae4f583af1d160eb400e8015013e51b212ac027002a052c4d580071c6208b41d68e770c6e0ebc745861f0c320e8c013801d0c460ab472e836b07e2157c06f8705101a4a7c769886d25aa1974367886710ae384c0c682f505b2391c0358255102a1a843548ec886d71cd40b286e113cd05961d78e8b075a39dc1ae83f328da059474f42f1875a39dc1d984d709fa3abc2688a1905e23abc26b8a19075e0ecc337836a8cff05e4295466f8a5605e49ff46598936270a26bc6590b8a135c25c83af075a10f404e866d93b2247410e88ea8cc7198c464821111fd198e10b82131161196626b84b92616253c26b83af075a12e421e809d13b2085c47546078b861cd41d883b30c0d192e325849109124012325d13f0916402a323c9c3043a234a303c1df0c0d18be14c8a7c8c5b178429544d785da27aa220c5550ab22382176c4d705da18bc22086c70c590bb62208407081a0fd431782ed075e1b1c07c91cc8c5f135c31746338bc617142fd462f875e0eb44aa462d875e0eb4316919b0826465a316c40107f6468a2fbc5c30bc217da303c5e30b4d17d6a1690da89af03e4176444185da0ebc1d6844109ae46648eb80f90812472a26bc0f909ae46841fb91ee89af0ff41f991ac88830fc430c86110d050bb61d683af08820bb424386c52865121e9fa84030832103c8cd444185da110436284d7075e0eb4243843b87ea10047a742ed85da10ea278ca1f0dca269a26bc3af075a4fda24bc4d90562267a243cf49081a3d6a220c3af075a50ca21dc3af075a10ec7a68f5907e63d8a21dc3af075a10ec1ff840b233110ee1d783ad23420fe48e544278bae242a176c2ed075e0eb4213443788224be2213c4231e920fec7a54423880e0fd47ab42ed881e0bb220dd1a70bea471a1edc5f30bde49321dfc7a1108213721b5c54114290bde468849b11a50bc62ab88d885db0ebc1d684150806465a168c11f02362bda163cbf715d60474530425380b6094a12fc6310cfd094e01881a304de0232122c1bf25bd08be109821d149d080627f8a490a0107a681181ff213d059e2df85f882c3294c5b64101941224fc06b898881fb27344a140df807e4f6a048ce5d0e463ae2004c71f00123a9a045ce8109123aea02ccea30e46394a01cc48b0912379a017c59d0b2a514a003c2f3000e4e6402c800726f200e4040802f092e528c10080911cd638f4019863308b208bc02e92d7101a205c3bd808b04d239448098eb502023acc07e865b01bd040635b8eb881fb378471e8eb3051e123c64e40df9cd618cc1d2849700f2514475986850eb61b3c75b8671292a526a048c059007200bc1008739012238d413690e310ea21b406f845f1b720f6c074860b1bb207a416840df800e4de401c8081005e125ca5182011832111429a9488812300bc02c800700720804a4c927110ee438c04882751c8a38ca048c20100720164017949924e221dc87194010ca2391c35b8e4080b3001c9bc83af007200bc10087390e6e08c402c81611cda3ac4019845b1b8a012c0488ebb0cda189c3258ebd01be38fc136805d0482022c3b9927102ce1c7c6fe82c51ca5037e0b0800701223aec03f90f88123058400393791d6208c40488e3f1e5e192c75e871d1d4601fc33a927f0a425202048c161005e0164736845b1b8a001c9bc8eb1007200cc100826d05e203a46f14059800e4de401784972946037c01c8081000e4de4017849700b21114a518c2f000e00e40178497294609d41768e532026040202cc00726f200e401784972946080460c82ed1d6209b49b18e3e800f00bc24b94a3000e01641768e8080b3001c73180591cfe18bc01784970072020421f83a52946080439c873508b252646a289db1832203413a826d1c9638dc80984371d0a3a0c342865124b901660038e63005e01647408459007200cc100863325ae20344368641074a1ce439b823109de02ec00a86270cca19a407e8e871c6e3a1404882c71c95016600393790d763a2a01cc039000e4de42538d98807300bc24b94a3000e080402c8e631b32058474080f31b76)) (q (ReplayFast.packedGroup 6 0x118426892f11d72517c00a8e9f0e721cdc27e8e47046603cc19f86730c4e373421c8ec90c8a194404a8e7689fb13f43918eae89fb001c718863103f23a2c1f38ec909f719ac95c44d188c2134226bc36306ce1bfc18192d289a303cc35e843888c33a7c72e80071c62168c1b1859506ce1184723826309a2135c73b840707e63abc74593a703f21af470983051da63b0c23c82df08b2300a26bce9f09a2168c2ca84350d7a03cc23f44d19d720ff42098e8b1d5e07e4a2f44619d3e0d8c1b380f3067e118475c83fd082610247458eaf1cee496484644619d92373474f80071c62168c2ca83dd0d7a37ac761847f091e0a0422f8c6a80db001c718806d1cba4bc413782631b5e2284723406d802a001c71887390e6e01b46d7827304ca3ae472382330f2e19a4313863f08831b2473b859d06c63a7c205943880db0d742ce83630b2a07149f2806f01f201b410780f3261a236445544399d863a7c0038e310b46165423f8dcd08be0a04633410f9aa2212466a410d821a043c1aa923487b70e0c05c8f0687670d941ac82cc803b00748658b0304262de21d8d29900090a7e00a80c1053d0ebe00a80c524bd0b468218ef7032a3c22163c2d1058d0eb65278a650426290217bc2f7075a30ec2a18c38875b153429e8c4085ef29b4538853714dd039e9f180e682cb059417b8fcf08b23f1a17bc45f08c246820b2d1f11fb2116c8d740e79a5e34d429e8aa4804f2efc5e1910d167d007600e821504362c0200ecad304422dd200ac0150c32188c17b81dd01ce007426b85650b8a3fbc9d8870502ca20cc2f186070e0249340138eca82cb00740b28aab05ee039c00a8fef2762135c1d68a251356157c3728a050f921ec200ec9d9146e086c4a780150d1a28ac17b80e7003a14dc512401d85ee039c2af93d30e221c642f688630f461ddc17b80e713b20054512801d09863fa47d689ab02261b946e842f785ee28dc26b8535002a15ac2b289d9123a2894109894f1066181c4da8701147a0c6c9e442f78d8a27620b2c16500290bb66108fac84ab210441441658ade135a073c149002a184431181f709f61342045c5151da5008e2489208803b28945638a3c802b008c4f58015146e008c17684410d5a15dc00e88b705da07742af85cb0cc60594926877b0ba6179435d401d804600541768577146e0ec41d9866d2502179436740158046135c25f801d0116095400a82f7106e0f6a045c75509ae17bc39884bf03ba157c1ed836306ba13b404582f701ce48e427e408b8c3e184434e8731075e278c437808b1d210bde1d783ad1039007625f80230c32184400e82f70b8a17f42f18aab0d061ac217bc01d097e008c30c86110d061ac412ac9b7119a0874481401d8046005600e8015013d008e12a82f709ae10e425d86470cb2008a323c4bb0e62135c46983db06c603b491b84fd909a191a17bc2f7146e1d5c12a88b701e6499217bca3704aa0ebc25e86cf116e157c17b8659087247dc349908509f919662af87310c3e184436680f324ca1a7212ac2550e1628da17bc2f70446196212ac3af075a12ec21f86c7102217f42e2802389ae008c12a48118bc6204246cc5950b3a17f2469c1df03ba0952323c6471385204640889d88c8f234c10b893680471cc430883af0c4615a42f186070dea17f42e2891d0c8e008c91891eb0912482a468d2d104ca09cc8a748c984ea09c479344f18dea13c245ec80b0a8220ea45bc8eb043e2472458cf6d04ca450a437c9dd12da1a444f3486787fa105c7a4484d909a00e474988578922377a426c731075e3a0c1148e7a906f0ebc1d68e5f1b36365c6c9481da96a39ec6cc840b1cc51ac61d686b0903716d4261811f1751205e2f188158736082a408c8eb042e253a3e4ca0513d6126450947b1876e106a3bdc77b13de127c4f1477b893612744ee4767a8d20b32398c61f0c321aa2392d17122ba0fdc8b44719940a126c50947118bae284a385c8eb04462762268c3ad076604f426846c58442247235dc6bb0b5e17b443187a30d8a248442d821b12d513c6278870b244e1c548c6470b8e221c7c8ca44f1a32648cc38c9224804f009c2784663910a13d47d642558cc609544774701936a1c0c51546b18d621b6e828904e8dab4ba4a1e46cf8d9e414c46446cf8446509a362c9bf043624c235dc9490436274a358c3af075a1ac482b83f70d6b10147a546b1875e0eb48cb84372399124e1eb84928d5b0fc42bc82ec8d5717b43d888628d3f1a6c6a146598cb226fa349c5570a822372346c3af0bca05cc84293fa8d03171c0a185048cdf221436087528c6f16dc2fac6e52495157e1d883ad0b9e12dc064847a89fb17949ff44fb87121bda0fdc38903f513462e58504884f173c7d443a38dbe0bc21b5c31f049a44ba178c377157503f61be8a44808302740ea40278dbe0bc2011c0fd004e14d42df85c90b8e16542cb83b10082187c308801500460e8c1b5842703ce033434e8fe109a2087c45e869111c91346517869112f1109e48a891711ea109c48584978936216a1b5c3a30c3e18441b589170d3a23d4348907686d70e8c00a802309f6033410f836b1f290e8e4fd8907043e2342013c02701f90956331892b043a22da013c255004e00540a683a3122222c424b8915044623fa1d1c027002a053401183a3092e13f445e86df11ca) (q (ReplayFast.packedGroup 6 0x24475c818500ae18fc3e18ed30cba01b470280071c621ce439b859d0b423abc294850b030e01a44f2881f0c4e4cd43348e4704ca01ac6d7804701a6384c172819a830f3abc0488eb900763a2c1fd8256830b30940488eb900763a2c2ce85a1030e0614757840307f636bc74f8435111a4ff425985290a8a35f20c2c0911d7200ec7458c25030e18fc2ce85a10f863b4c0c28e130a66145462141879cee0fcc12b4185a4b236bc1ff825682531cdc3328704812b16742d0809480d34bfc1ef8e4700d21e5c70940958f2e430c299409181223abc1298057000e38c404a826704e6391c3c98dae812b015c8618e4700763a2c04a8ec901223abc20088871bd6001c718863107ce03c474f409580763a2c0488eaf0e6e16742d080951c8e225404882531d5d025612980071c62099c20084fa812300ec74581291b5e02441fe82fe812304a46d78057012a430c723809100763a2c95c866b1d92221c0768dea8253015c04a809100763a2c32a859d06c6101409490c70a121c2417c94388253001c718882110f6097a04ac03b1d1602546d78405000e38c4048865504be101402f80071c6200c41e84095812219e402b81cb012a00ec74580ed01f249646f58e9f2952144204aced300763a2c2ce836306ce168470985330a2a0254723830b05ca301204ac03b1d1601c460f809f07ee011c73b409180763a2c02b80071c6216741b1826704e6391c6d780ed00e2072c07c809f1d3e48e40c383fd287100ee0038e310076025475c82670121025601d806d1c0a001c718835d0b2a0d9c2d0866726823b3c16a82b1012a39dc28284d919b9025600a8e05000e38c476782b106ce0d7416a87390e6e16542d0863f07de189c757850109aa266a01dc1851d5e069401d8eb90cce0fba01dc1a5030a3abc04a8ed30cf20d6c01d8e9f082e36bc9ad94b68077061475781a5000e38c431881291c0a00ec3db8881012a3b4c35c8ec9077211d40f58dcc877319e421794b683d7001c718863108a611cc34a8ec28253001c7188631034a061475785a30b2a07ac2798645101e3b0c22981291b9a11fc140823d0f6e22049d686b91d9104a60d281851d5e13cc40781eb0c160d6c23a8e9f082e04a21adc59d06c60ee4a1c403b800e38c401d87370e6a08fc31c82a306b63b3a1dcc1851d5e0ee40d280951da6148c44494a68773015c2ce8363038650e20d2c1851d5e06941dc83d50ff2384a1eac59d06c6055ca1c43b99d3e069473b80951da61ce439a83d518321164761869d0d7a0ee21eac1a5000e38c473b863b007e025476985a30b2a114c23c86bd1d72194c1f043b98c8652da0d2ce77034a3ae420884091b5e0bfe07c8e9e834b39dc0d28daf0816095e3648e9e834b199c73b81851d5e001c718835d0b2a0d9c2d0807327ce4d0470282d51d9e14148894185812a3b4c2ce836306ce168429a81851cee0694709852d0a1e0924723830b05ca33cc206840f1d7210b46d741a5812a3b4c38b84831d71061604a81850cce0692129c7171da506960d28ed2830b02547698185034b1c5c75c41858e721cdc31f90ff252102562ce83630f3250e404a8eb9292a3abc33887c50e721cdc03990ff1b5e18fc2078e76812b19c404a812987d636ba04ac7991c26015ca4a8eaf000e38c4018827300b6069420c808d0ee221b486193071c8e0b649c24091a6c6391a02bc0571cba02449768ed30e2a1c6c76784d11d5d024672e80070e6e0d7439a83671d72024438f945f1d5e3b3c38386d10c16118202bc129030a3a2c12480571d720244a2f85211d5d015e0948233030a3a2c797867500ae39740038e31012a36bc137803106c60d9c31e863f1d9e39dc21887bb253e486475784f728560c120c2c015025208cc39c8737030a3ae433484d70c4d06161ea81291cba001c71880951b5e09bc01887370b3a0d8c1b385a1080a18c40c28e13060a094c3b9929d112a10e411f418582520bfca2f412985b239740038e31012a36bc137803106c60d9c723830306021e647458e230f821f1c94e9349086242dc7678eaf0872149411f81290c623ae202bce5d000e38c404a8daf04de00c41b1836700ae0b641dc82571c8e0c040c2807d1d16388c3e087c7253a4d2421890b71d9e3abc094843926ba3ae212bc0571cba001c71880951b5e09bc39c873700fe095c74590ff09ae3ae42028c2489af39740038e31012a36bc137835d06ce18f431f93ed1d9e51b41568bf287730d8c1b3830300f60c1202bce5d000e38c404a8daf04de16742d0805700fe01ec7458e1307723b4c29982df0a2a30121dcc73725dd015e02b8ed307724c1c74543b980ae3b4c7238e5d000e38c404a8daf04de1ce433084d70f8e12341dc8e1300ea37ac147944b1d91135e723866100ae3b4c72e80071c6202546d7826f00621cdc9a4929f216e3abc26b8ecf08621ecc436848d0772384c03a85251bd61c3c147866b1d91135e39a86d127024bb42668e77290a3ae202bce4700ae39740038e31012a36bc1378031011e1f043e3929d104210c4767854d00fa3a2c27e84d68a9b39740038e31012a36bc13780311c8e015c04787c72692384c0d1808689fb36bc40c946d27023aba268c0070e6e0d7439a83670c7a1d9c9b84461a63613d41664439800e38c439a82a3055a0aac76785131c09025607c8e5d000e) (ReplayFast.packedGroup 6 0x1c033803680cb195c12f887525aa21b4318806300ca4e4472a8e9305ba0b6c1258ec71c221e64741405f806a1b2c360802f00be00b2035c0671849017e2ce836300be01d2033c00700d6019c70c406b800e09c41358e1480bf00541b485a30b2a5194023806b0942017c04f80ed01e602cc23f83cd079e184c0a0405f80e6017a035c0470b461654036403786ba0d9c1668bf300d600da03dc6a70a5501ae39b85950e6a168437b86f90c9213fa033c27104ce38ca02fc00928d5015e72782ad1d4d00ee1b383630606393c71d803b1d5500f66d580071b1a36441b183671b1e0c0c01dc263211d00b601d802c8073116460c4037800e00dc70c8e2f055e37b201bd2e7055a0ac46f8402d800e38ac0178e51006a0d8c1b380391b4209bc0168e3d006e00f402b8eb706060b7460440578e6e0d8c1b387990ce20c043834037805e394401c80071c5636841378c24805b16741b1802d28723684016803d006e39ac20586cb1d1d00de1198f2f1ca2383c0d1805b000e38ac018826f0c923ad43da8430805b394401687990492148ca4b8eb6805b01ec11980071c5636840188e5104de1cd473f805f007a00b40c9808d0ee649c494e84311d6a00dc735863b00ae4a9a01bc0070e6e0d7439a83670942192416686f6805b394401e8da1006e00b201ec6cb012900de0038e2b1ca20d741b3803d006e12841678eb5055a2a2c0288151036e13cc7504037800e38ac728835d06ce0b3401b403d800e38ac728835d259e042401bd0c91bf500b600a8da11cfe017c0038e2b04de16741b18e6b0daa39e46fd8109005a370c0248029015646ca016c0071c5609bc01e802d01e23a3a016c03725e600b201ec59d06c646ca01cc02f0b3a0d8c01c803d00ce03b43fd80f926c6011c04891b280cf001c7158e511c7a098c9a280110086011c6fd8e6b07b21ecc43692d500ce4b7c0458eb7011e01ac38d8e7f054e3a82045c5090f32149473f8ea107ea4bfa033ce51000e38ac71e826306c60d9c16c83031c461e6473f403d8072001c715802f1ca20d741b183671c1e00f415182cf059a12840218e6b0ff618ec01f83011c7a098c033823f0f6621b4047885f1d6e4c1c73f403d9c1e00e40038e2b005e39442d1859d06c616541b3803d055a0aac75a8dfb0942010c73587fb060238f416d80f901da03cc7478de1041e370c23d81ff08b62e7a01ec039005e00f4038833f01f24d8c04f8e8f0116011c0488cd0807b383c728836306ce0c0471e82db033e2a1a01cc02f01f23a3c0038e2b1ca20d742ce859506ce00e40dc81c1059a37ec91a8ea10bf20aac2f58b1b03ce03cc6e1403986c61674a1c820b1c1e00bc07c8e8f000e38ac728835d0b2a0d9c01e8e6b030a3a842fc81d10bd612841678eb5055a00e45cb4185805e03e42ce83630416383c74780071c5639441ae8367038e0b346fd82ab030a39fc0768de1091607fc5c941859c1e39441b1836703f23adc18282df198500f67078e8f000e38ac728835d06c60d9c1da840701223a840fc81c71d6e0c141668dfb05be0aac5c6803983fe03b46f0402f806a1b2c01c803d005e0614612800704da09cc70a4185830a00bc01e803500721adc0038d8f1b4a363432b863104ce097c43b929d00ca361c07480071b1a361411e86c11b45061601e859d06c601d607691b280cb0a3c0318250805f00ec747803500721adc7598e3d007a00bc0038e2b0b3a0d8c8d9943901da01d46d0826500620afca488e7e807b00d401d8039000e0d741b3803d1c563a3c71e8065030e02546d09495081609940188eb71cd6197c0958e0f0386148ca0882d50685019674785a30b2a3a842038415296239ac6d08073008e061201ec039007600d40178187007a04ac032841708123652032d47f1b3900f67048065082e00f20c3c1cb000e168c1ae859506ce03cc1a183410d8211fc0c38091008e04ac1e684f305a9061e1b18367292a4a2c291830a830b4f94360806d81e601b2095c7370e6a1924a384129a916105c20c8e8c807300d435b803881173acc2448e7e807300d401d808b26c600e47478eb3025239fa01cc03500764d8c04580070072001473d8e93184a09cc6ce80ed10ae353201cc03500764d8c0458039030a001c6a684891c5a04ac6d24185800e168c2ce85950b42366470e8273184900e66a680ed007208a4741412989123532045c08b26c60246a2e94b281171b049b1808b012a03cc0238090812b38247478da107fe39fa048c5a30b2a11fc07d83cf00e24d7a045c5a30b3a0d8c2ca80e900ee11fc9c982590c160bd41e7820b001e0392036c47f0b2a16849cb40698caa097a02bc23f099a445a01dc6c7006b001c718803b1d16024475c818500da38140348e770c76061c75783f5006a203496a80571c8e01ac97f93830a1204a4769405780ae00ec74580911d7206140c38eaf00da38140038e3100d239dc31d83f5006a203496a819b1b5e134c2d0859509fe1e5c04a87931c26022c6a7419b800e38c413288191c8e430c769418780d206140488eb900ae001c71881871b5e099472387970881061e02b80911d72072c0c2806d06ba16741b185950d9203b491c88d9246a22aa034c18501223ae401d8057000e38c42ce85950b4218fc3e1806907de19a472382651b5e49640e586c9220101a600a803b1d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ba241c2330462455c89182651f0511d61c08d0d0d22208a239c2811f7111be0028fb108be447a230c23304621b0435e844191a24b44862826d223110ee4968d0d123d10e6119823125a23cdc77786b3051e3e0a21bc5950b2e495a21ac5af107620d2218c331074510be2e2930b0d9618ca216c4b304be1b042ff44238bc23e9c2b286cb0bf50fae81c892487d3228c45487e91012321a1f3c32705e10f8e179804f0a050bf62b1933085f70bf417d836c87c3130c2ed84490eb901a6202806887bf16dc09184de87b716e4224858c87b3003494943d58b5e1b84449880a875b0e24a0241298412081c2c78128831b0044006818c845f0eb41ea8ad1045e2d8a1eac211042e2bba1e8c4b712a50ef61ca92b6855f171c15740a78a6e029a1dcc5bb07b50e2e091863686d3102421b423d847a2542046c46f01190aa61bc82a881170e140454367861a42ca1adc8f7130608840a58988867f12ec2b7930a85ff246416ac22114650aae16a82ab11890be64ea835b12310ade1878299056d095e1c485d10cdd094635e86c71a8508f611e8993062e2642114c23704624f620d6c4cb0a3d0536109894a8297095c17f891906ce052c17c8613002600943128231029a4a920a5c36704ae0bfc48c86130026009431286f702960e2c19f8743045206b41288dff1c02495c1cd835a85f30be41ad433f8c26004c01286250dee052c3a181ad067d0d9e186825705fe246410e835b210a238c46185bd071e0be41d188d484af0bfc2b285e10c3618941b3883302e61c1c297852d0b22095c98543679232084c17f85650c2618944a284bf1f4e38942ff85c112721bd436f86c1125a004c010891f019a1a4405c8fdc86b7087410988b2867f094482f430b896a097a182c5e304150bfe48c82ff043a084c473883312950c0e1c8898c85ff0bfc18d89b085ff2464109821d1472239c513894b13621c0c1728a2105c316fc2b582e085f316fc2ae82e085cb16d436f853b08ad0b8625f930a85bf158c2ff42dd82ce16fc3c242d5855622bc11088de859f0a6443c42bf8b5e4b32153c5470e061ca2130c385113d094612882a711a909461288261133507ee2e881fa857725643964229845226444d6832511850ac613d92dc855f12bc91641b789761bf20d6c1b70dc206b2156d105216a244a153c2a7117d0aae1558223043e23ea155c913043a2722153c123115d06a60d481ab036606d477b41a9854e3cf40d48efe854f06c40d3905c83430684153819d034e411a153c1a11dfe065478741a1835606cc0d08ef084c3046c486425f8b82214a12bc61b003612e494842538726252a128c11d023e23e2125c24b04a241ac205906284a30fe41ff906484973bec77c83f31df908f61888323135908a61148313061e2312114c8bf0632264a107c61b04661894a0d41f9851e261a0f5c9630dc225ea0f1c013004a173c44541b7934a1b9450d41ad8dbe266a0d1c1710e0a0c2a0ccc1991e1a425c0d690448333066477e81a320b506660cc81971e7506962439425084610ec7a44187802e00340c3419f88ca161c26e419b8bc602520c3c5e300e2038c1044185906a49b470f417f88aa1fda0a0c4bb0bfd04ae91c812986aa4c32082c2f31a96058a06fc63b00624bcc06f40d180f24a4a057c16300a60012053c4c30baa146204ac5c1096a17f2048c16b02ea0a7a047c6490ea5023634380af08a1005600a9248811700549544077802a49da03ac015217901ce00a817e80e300541f4406d802a485a035c0150dd1019e00a814080cb00541f1405f802a1baa02cc0152509015e00a80d0806b00540f14029802a00a2017c02f205e122c8ec402f8912123c80d402d80e60b82004c7550cc6255a003c035005e00b4004800700ae1b2c02c405b89e606f4082405980b2510c02c836306ce0c043de805b0256017c74e84091ce5017e02f840928c1017e0958ae280b701641b1836706021ef4a20405986ce382433c809126b6011c1b193470602510439b870d0e0e1c243058e2525c1015e017802d00d6001e017805900ae00b4004800700b6524ca20405b8b3a0d8ca1c4007800e0d9c1ae82cd0e6e16741b187350dee182c02d405980ae00bc004800706ba16741b1873506ce016416784f5277a016e9c9807723650166017802d0012015c39a85130b3a0d8c55592f504c2510202bc035005e00b400493630cf2015c3658e0880af0d8c1b38071006e496407c8090807b130c01dc5b5175100e602383cc806f3c741828258806300c402d808c80130024016802f006e1cdc2ce85a1112a50fa01bd363001300b40178035000e0d741b3806700be00240948039007600dc02b8d8d1b3e36a42068d950c92128435f80a7059a36246d1803d1b09015e00385a306ba16742ca83670b4210642088e291d4e39a432484a10d7e029c1668df91d4636fc01ec2ab05022f8201dce4f0832364201ccd8f083238ea01bc00706ce0d7436b82cf00ce0d8c01b8d8d1b3e0ab4200803d1b321e641808d8b05b62fba01bc00706ce0d7436b82cf00ce10642028e291cfa00c402b843100761ecc3cc886d077a3832004c02d005e001c02f8067006a00dc36086cb0d6e016431580091c3236447198e4d1caa019402e82bb1baa03a46db400980b2168c2ca80090e4612847468e6908f200e201bc02d005e) (ReplayFast.packedGroup 6 0x83c079802502aa053400d802101ca00b41198231217e402411d814b01ae260c1ad82051301052e4e090dd133208140a5420f804a00b416a86c9041d094e01682d50d661b2412982f904ca3bb40fc8f7c85f308cc11890bf1ff207e488d42d5846608c40d2420f804a05540a6801b004203940168231041e437416a8ff90202035c10d898285ab00b4012823303460ab636384d084a708cc118913d000a09947b3420f8036008407280fb041e03242e28231005a08cc791830d06061342107c14b13a9009623080f30c2618840aa869d0026006c012820f0b9e109c8c7838504a60ab421681c727ce15a444542ad829a086c00d802101ca08c421c810113420714191823b1fd9094e0a68155041e184c310869d231e0e14360801b0042039411889c11306264c06b823b2001083e07986130c421a7435e86c30d82186c31282ad05f210b4210856b03961c142784155829a006c01080e50c42186c30980130462055415682f9097e255c3aa856b0ade43ac354868327862aac36683b10d3608ec06680fb038e072c11484ff0426264a0d2cffd0347068c8a582651ee9068e13982671e6505561c482570c36184c11980130036189411892651fbe3eb407980f704a24c4c78c93af088a4a440d28aaa829b05340d1825102a9068e0a6892304f624a4016894503460524102933d127108167cb838509da11ca0d1c9451252094c01683ea82ab05344948373124600b4119823104ae49947d686d7016a03cc0898dcf06ce3c643ea82c90fd2249411d82b8829b23b40a68928805b0554107868b0c2608cc3128231005a1b1c3aa8f1908760bfc4ea402d8c42186c3548155046608c4220868b041e11bc3648d4302aa186c30982330026006c11880210d06068c1c392c724e61d34066843701f60394102802d0a2a134c15582c9039e10a411b848921ea121c7b04237886627020d1c6130d16083c2378d4302aa189416a86fb0b9249cc1aa861b0466189411b823109a60aac156833b20f6068a16ac68b041e1b246a181550466004c00d823100421d2c2c785cd019a03ec07282d509a511be30d86130c4a255c2e1868324e61d2c2b483870df50556107868b0c42186c309862501f205543aa89570b8649cc3a586a9070e1bec36685692681055610780f324ca1a2c4ea846f02aa1adc21980f301da03e4155809d146608844798901093a142a237c9d5041e03cc9328989044223da0aac9d5041e03cc932815508672824110890882ab28cc4ea820f01e6499407680f90d1610cc58b815506aa48e4156443381e603b407c843308de142c11088f288df126c11089048867188430d86a8841f083c4ea425f82c6184c009801b04be4b84219856b013d08ae2f58004841f08ac36386cb046608c4107846f01e603a41b38f190906052c06485c503d617e491c820907364c22241c2ff019225f451c8691140111ce26c8439127d11be115820f04ba1d5a16ad3a50675097636386cb0466006c118814b09da43ec2e283850bf213d49f3825d1e31083e11586cb0d16006c010858f05aa2c5c237814b0bc6178427690fb01ca07ac1c280fb061a08f4254820e88df1d5c11542d58b1e08ac3638233046203cc1b38f1905aa032418185e30ead0b5648c814b05a910e626b9129042e237a210c013003617fc2b28563013d08ae310861b04561aa4016441fa06e099c80643efa3ca099c89c402d8d1608c4891848301f203b40799209207a3f8c140845f12e225bc2458163005a47a2115c233045603e407680f307de107c8158fd7286e450a20fc0f901da0fbc079868b0462107c7c6851108be25c44b7848902c600b4810441f8466123c0fc847312e10fbe1198231000a43140fc900084571a2c30d86130466006c118802108821b2428a822b218a07e480080e901ca11bc1f7848921ea4a44210841f095e17fc0b185eb13ed0fbe118823308821b2428a861b13da058c0cd83ef141217ac257422b846208cc22086c90a2a10e4115852512e225bc247845f095603a42964525846208cc22086c90a2a10e411582810a5a03a4255848f141a1a444f644ab9dde099480644398c36184c341422b88a618d4118823308821b2428a84d3061a0fc421c86850456259c4b8897b115a25849d693c525b61a8c43f888310021d6c41c87a30db20afc2554439846608c422086c90a2a1a2c11d828109fa123c24485250a5a03a4806826508720d6a296cee304ca3ee2292c0c912a6107c7e644fd9382266427e89190a430e148c74515846608c445880048a2708cc903922b207645540fcc48f03f1144681d82812001142e1198231000a140c1408f8b1fa60a3c7da4503a40244f4147902689ff23c447c823b11e513f611082131412066c49944fb81ae260a27bd04f0db647fc2088f6c89eb004c01286fd0ade054226cd1292771135e4949129139100b630d802c89a74bac89890d904ca3d1a243c265090d1346119823122aa447c1328f80890f08cc24344a1846608c48c6913104ce4362181c0b50d82184c009862500420334181843b875a4bf47d684a1027a1bea181c4d103d74f1418183a110021e8c51c843b042e28042dc8d0d05e222e492281ea89a3260c4b389cf137609ec1c0869126463432250c6c1094112be11982312292443c1328f7289434bf41a14487a2aa450c7dc828108be)) (q (ReplayFast.packedGroup 6 0xe941d485b90c0a343202bc9d707c2170402b825d123612cc109821d129a23a400d930b0ad628ec17f8a2280af015c12e83eb05fe079406d823c80af23a412e83eb05fe036c5018a230966389410b894d0bc6463c2138355041a051c02b820a87d70f841f5875514750fae34f8a3a87c3036c50142ff8a9e097a171c0e100b2109a114c7510a310816026923a82970d5427640db85fe255c0a582e301b6253451d88e9097e1ccc2dc8e25040a28a20a5c2e301b60bfc229822913d212fc712814b14510ebe295867105ad0b8e2f180db05fe12fc0b340db94460ebc06d8755075e0b8a06dc2ff08a608a41d283a7236a47741e683cb001a036a1d8c3a5075620d437392e4875f288c114854f13d10bfe1d283ab075214d41d8891b07c2288c2d983af129a085c4748fef1352097c3728a3b09b61d546a1926510861a2c05a82fe875f0f841d8891b075e114c2f18a23145214d411483a504be15d451d8fef247a3eb434c89a913661c240e483270e0645921f0c3b1123615ac474814913520ccc0048a3b131e16e4370839105e10ec61d8856b043a23a21d8c5351446097c51d801b042625321d7c55d0bc214d4511801505c7097c51d425d93d208a611482e30976178c37e89d7074a0eac51d8a230b6a097c56386df0a6a14ec2a988a3145223a4420809d02e6097427042298452006c4a6435ba5ca1d1a181cd0d0d22229417fc82b08d10be636f92e485c708a44a642d58bc617142fe42338d160eb2114c4bb045208cc3aa85fe8463231c4e28cf111f908a61188228840b07641d583a90bba151c3b0884b04090aae2e285f88453275c1558228855b1fdc99c42538b824a1a114ca3b045212e4129429f813a073a129c733046607641d583a911d20a7c514853b04a61fdc44e82131016246c7f789a884a716f42dc8252853f1ccc1d583a91c4a3e9c51185a9157a2b1a129c8e91236280c1298a22845328ec114829f09763894514429f945212ec14f42ab8bbe284214fca23074a0eac36f85b509b6210445187bf05fa171448d425f874a0eac36f85b525ca2b1a129c13d095a1664941422991d217741298a3b03b20ea41d587330efa229c11489d71016084c12f890f1fde267212fc2371a1a246c7f7896484bb044c0e742539476076411485bd0b7208f651182379236370450142338ade08c447442298b6a08a2118c21713ad08a61d283ab07521ccc36f820f8f122152102c3ab074e056428c41f98bca21ca0f5d18d1ef609a48a741e986360c8418a8a8883c705545b280b2834704b40aa41878bc6037e039820a8063198431d803301be00c43b9877124e24a7443692d508fa442411f8e23091a431c7f885b306f209ec14c82e307c104360ee810d0b4d034e0c680d28027004c0c34091802602420aac013075d0536009829e8117004c0454075802601d2039c01300e501c6009807080db004c036406b802601aa033c01300cd0196009806480bf004c02f40598026016202bc01300ad00d600980348053004c014414b8a8a0fc4284814d0bf2174c0d1814b1aba35a45e383d706ee084c5a1924518de33641938155012e4a2c1208c2f047643a20aad24519b21b842a281550e5e223c44888310f46202c3c8857d1ac6146409e8a5a82ab19f4617414b8a8a14241f8814b179e0f5c24c91cb25164cdc9498f630c16199c00691ef079e500a0a5c545029a068c1c98155029635c49228c711f4a336a0aac50907e205520d1c50907e22edc6908d2b02ab12641eb91cb09ce03440f4414d8a8a16a42e285bf029a2cc469f8d2102aa34ca0a6c54503462d645a18b4d06ee1b7c0a68790834715141098bdf178e2f540aac78d0dbe05361db84c325c9052e5e78b49042634aa080c1430ada0abc2cf9282805b07cc0fa83550b1e082a012c5cd26f9008e2d785550bae127435540218b8a3e9a00dc5e3002b170c25f93248027257c4be86210c36184c1198013003608c401080250d821b0c35e86af005a040407680150d3a052c948809f109e000c11d841f07de13f42458022829703cc076809d0556078c2e786ed0b3604aa00ac10101e603b40108025005a1af436186c10c42186c309801b0c4a499434d82ab20fa213c04e927f002a052c4aa81c703961284114823c829708cc01286c3020203b4118802101e6499401686bd0d820aac42780030c36006c93f83ef013a41f435789e1130a26bc126864a82031184012402d8d861b0431086130336178c2fe85c30d3900960a58025005a188430d82330d5204048a8414b805a03e436482d4820300940168233227a0404247900901da0b543639154820300b40128233046242fc11d89c1130e26641b9839122aa1b1c0d1914b01e609c41d088010f46040450690df1a1a246429089ec820349943aa8236804b00b4310861b0466006c1188101019e094c07c86a9004a0014281920104ce261c24891f927a2473a012c02d0202033c12980f90c42186c35482f903f2099c012921e820300b408082ad05a9040601686210c3608c407c80ed1ff2099c3549033004b1b1c2894021805a006c118802101ca009410780f9029604047fc826720661b1c35985128203052c107802502aa053408084fb1381040607980f900360084072802d0c42186c118821b0426040448c825f0b8a1aa4289825d03d6178413180028297) (ReplayFast.packedGroup 6 0xbd4297453391923dea296c6e517a514962c7936c8a3f19c49ea4515a84214aa289d3630d4e0c1a288c5b10b562d3213ac047282d07ae0f582751e8e09b4898450b800a142c13882632275142e8b88267224d140e1be837b165d103620c840d1e9513fe2ab8aa689fb152c69944fb8b22488227ac6710cca110a278c391195513ae5638b4c892b175c224849b0929138616b8532875f05cc2f283af265d137e0f0933e89bb011c02881ce89b301440a9432d8c160f4a051c0a3075907a619281e90659135e2a58c9289a3320c18a8c7e865b2a4c1968cbe89934c7c66586df198d12e61908bfe896712cc37741ed8b2207b2259ca49257909d613a81ea895f11ec275847e895b1b7c26f44aba0ae0da435a9196864b0c94254ca9b061e2a42192c319064a330a250c5930165125e00f84c90a3d11f60bb847c892316ac2d68bc0891b1b9c5e04487863e1872241c49f258511f60b6802887cb0f9421e44738bae126c70f43138bae126c21a42cf86260b3a0a8c54b1a61042e00c800d02a1041e00f810b020d11be7908d7c88c3153c372872e8877152c63944398ade094a0b3c56b02cd0f0e1e1816284eb09d49a84437871e341a219c11100510e7e1c9839e807700ec36e441f80761d921f5c03b0eb10f9e01d860887c700ec95d43e1819e055c9c443b1851a203c87d43ab876a136a1d4c38500910aa63d18733273a4b642c082a8874f0e4465b43a58bae35b21cfc38f1745097e2a986df0ab61e3212ec6e107cd01262e284ed246a0124055c39b030e02ac91b42418482180c1f1403b8076097411089d680af15b404e83c10962111201dc057007628d211bc073040d07e692782b681b70bcc78c403b9236036c1cf803a81b7036c01d81f919e228ea0fcc55711d1036e01d83a5075216bc06d82370b9605242ab88c103f215542a0880b20aa232c46d88a5016a306c41588bb083e233a0fcc237029216bc399853507560ea446085550a82202c46588db113a07e445a81d9277d08de2ab825e81b700ec06d8237073d036e2f580db12fd0e7e2a58a22814f07dc7d5835706aa031405f80a682df109c06485cf019604b40b74303827603647cb815502ee024c0e7402d805a213c09c812d08a507e62f284c5026a051c17f80b100d600a41f281f885ff179426285cb03ba082491c812b00d60d8ca0440db8d22036a12fc54b11ad00b60b9907b109e00b41af835501c648d4999815482d317942298209060604aa01dc057146a00ec48d825f14760bfc48d89d70436088c1c48fdf073e22d449781f712760f840b4439fa4ca02fc8448fad0bca01ac474820901c6068a181c0bf00d50bfe01d8a2884bf097c51442ed8bae125a12fc25d05da25342d790851366263c1ca89d704be0c6c511814913521b8417842ed8436275a12ad2471a1908c6264817d02660e7a0b4c5ad074a0ea40b493a108c905a61d283ab10522104176403b92360fac17f8057007633c40fb8fab06ae0d5406280bf014e05a411889fd0b5a28b2118c0570b5e16e44fc4169816a015c1d283ab075205a451689f9128225dc39981d90bba1a443fb882508d105a605a83ab075217540b481d908721ccc10d87f7104a10da107c16b02ea05520b4c303128d029e0b4845300e2081a01dc2ff07d608c401d80a704ba288c7d68113074a0eac26e88431056499405a83a51422216450140a780ae095450b85b313f100ee02b803b0b5215ec2c093b7248a083c516403b947610cc08983a50756288c26e883d10620c0c09d805700760ec44d1403b827604b409c8113074e029c0ab803b0253114c094443380ae0eac1d38433142e287449d89f30baa0c0c016815712e614649358d0c8867015c2198a2d13f2118421d89ca88c3015c1d283ab1f2e268c373897709b64b8c6a4443b80ae0e941d480b512ee1a444c58469223a3ffa219ca3b0baa0eac1d383031f2e10cc425851902ae00b41d8892688670e941d587770f46136c37389971a1a2592181c0b5140625fc1d283a9060508c61f582ff08c208c412ac5ab0b5a27ca118c2ff07d61184219819304aa20f421c83a507563eb408984dd043608c212ac461086617740ec83ab074e0ea441887f70a3210ec12a821b137910ee932843884ab09547d6843884ab02d408981a308761a642378255143911be24d8a0e88770e941d3843a88c310cc2ee81d900ae0e941d583a7075228b450b89f924ca3eb434c85b30346044c26e883d10621fdc28c843b9cc207fc03c8dd6886717740ec8057074a0eac1d48733086649147cb85a9016a1fdc4128437043625dc20f89f8886f0e941d48969083e26f2219c5dd03b210dc107c057142e083c4d143eb85fe015c2e78dc1019249149328427019604b40b783eb128228b42198a171346076410743eb822610ec01d8a3a82df4c341aa8453040e04ac0b783eb00e1114e07180e1005100ee1d5893b0076249a21dc5d5086e10e610d89d0886f076410d89c5041e26521d8c5b5076110ce02b85db1415083e39983a507560ea42da86e7041d0bfe17f88e883c710b41cd85cb040e48e40bd859b02aa078c1f7442d81c641d2210c3650165107e348846887df016482a43eb8b36078a171c0e305c50f8624d893485ff015c51a822313ad0bae12682ea84bb015c51a4255874a0eac1d485b3047b119412a84dc81b7))) (q (q (ReplayFast.packedGroup 6 0x10b419b80e1025e0f9a090c1211a790f9e9a981cc824311bc1f3411798f6338c69e811708fe107c660846719e211bc34d84b70676121c928812080cb15842628065015104861bc8cbb1a122d5c622827b0532075c11d8e170241107e2338117032611fc0b8842d026200ec2e4841e890f014c9d4447f88fe121a098c2a10262281a23fc47f1a79121e233811719e22d5a1f1c27b01720dfc14383e30fa1119e6718d3d1976045c233848719822d5c0eb827b24a20de40c98d091aee00ec14c86330c561a6c25b80b50fca058c9f0833b188a014c11d8e16890f045c0c9848720fa48f401d869b096e18760748b16890f119c240cd3d16ae11fe1098bdc88df064c01d4467822e064c7ef803b9a7a00ec6b341179a7a045c237441f8d3612dc11c411798f6119c6719265016a3eb4089929b1a7a0de41c485d124a20e8420f880117da1f4c3f3811688cf34f4233846f852e2b32233c3890116463c1f3c3ef042e2f7211cc14d04710f8e3ed87ef090d0d4e04e856d03a90b9e09186e513be0e2a11bc39b046d0a9e2a3846e852f08745ab429580a63cac2404279a5b632ea127c38b155e190a11cc16308fe0f242278028822f0a9c3718f9a80970e242e88e1b009502a61d7884e807732ec1f7803b0152338c63d8fe916ae02e42dd8d0904262f74622824d022d048612683530fba1fc4148861d019e213c9b3411786360e1c13d8373072205a43ff880110061f6c3f7879f0fa61da414881f1050e0a0c06781130d1608e442793551afa4d9c6bb938b052e0b9a054cc7b00760fbc0548d09061e09ec05c837107cd02a65ab8d090ba233c41c49235061e35dc089862701131f9c044403b87de191c01d8ce3053a0cdc1098bdd07363ca201dc03b18f5022640081688077084c5ee8d6f089241f40678a31017209ec1ba85bb07220c9c622823b05061f443ea87d90fb602a43e687e90eda1ff414a829103e21a84351824f0242045c01d83e30d1e19ec3b9846704f2126404446478c8e0fbc5ab8fe919c5191e63d8b5724ca02d420fc27b06e20c9c1f3c16910021f4c141823b18890a6e1bb830f05522ae201dc41f07ce00ec14d82b48c8b1c0c18f815f0a361fcc175464386f64dea31ec32301f918e61bb85b914cd18de04980288c6718ac934877e8c631c0c28d853b10622cda14bc29724b518ae0918626825f04bc09f80288c4f1b9415b462598c202e4596450f8e5e143c393461382261e6a256c4c309590ab626182ac87df2a9c55b8acd07de184a310c6910c3e34321f7ca8500360fbc53d46138c42184a311c331074118865428a7b0c420fbe56783ef04a918863aa8015001249947d68d43110a178456280b502261a2c36b8acb0b663ffc925882d0fb1187e91488a48c370e4412e46198bb63fd222ac1d90bba14ec26184548c2729341098a5e8a631b5c2984611901205a2304c32702d1121e18f824d05d6121c0ff92b08927176c2248499092514062df85008c0f0e14876813302aa4c32302d1a323de103c7b24603952a1c0c55645fb94862a840918a8887df0cc453943d5a2ce3f1422d917a83c71c0c1ea4145828a114a039c0a304463482036c0eb1ac9016621681e301c201b41f7805906ae03140aa8073140d172e373939a8b4703a493245438b921a2c3a4854314b908ce36b823305d1115622a877c8a870ed4282434da24e09b48b8434589360d12159c6e52735028e11180a2854f0dc411d9361069a0aca0f9c6bf26a9041e3818c08814703ac0518d3903e634ac2a190830b5a126c2f6886310ca209c3b4810719de168c93280b505d21a2c1d686d7054d168e69f82ed18c9041e63282ed1a7e022e39a808a8147087c598408ba4ca02fc7d683890ba207741cd842d02aa016404581070d2e028a1d2c5d5074916861c78393173d16762eb8d2a89bf137c9c6458d8b5a21143fe8ec08afb0bb45e7457b8aaa17b2294c57b08a1145628a85288af71a241b640d3837e034a1edc73307b514be297825a830f0e6c0c345798a7a206a034c27300d1140e1b88502854f0c8415342c783260b1a086c39107262e2a075c579021a03ac111821b14ad03ae0758579021a126c111821b14b104362bc810d04462ada123c391194d04362bc80eb09360434110822314fe091c523410d81d6126c2bc82210446043452342938526123c14845798af2348202fc38700be1d3a2bcc0eb093634aa2bbc11d198d091e567804f210a0c9412a8a7a82d30dcc96d40eb82d2086c1118a5f02d2088c2bb85e9210a043402781e9067a1d5c8bd80b10af2091a058c5e5098a08c405880e301d60fba2bcc6f923261b8436f8a8c848f1be42f48a8f15861b942a5918122ee12f42bc410d8bd2091c086457782d2157e11184ff8442293212ac37704a90bfe563926d08e508c62e585e505fe0314095404f8bca08c402780c5017e114c0358208809f17941188145025201ac229804e89432a9c0f9c219176d05a60b48aa70432087c5db85e9048e2cc20b4c1691a4234ac27f8d3f0bae216c6324145870a05140f94169954e086410f8bb7166204362f287351a8617449329089011a04340b442478bca07743ab870d0ba20e249328fad211205a40999311021a125c0fdc08d0145013e91c8361094204aa025c247009e012c0fd4557960a140c629454d91364842297d399107e) (ReplayFast.packedGroup 6 0x12dc181829515fe195411d822a8afb2024311430385460c0c051455580e613fe27f8aa686070c0c15180408607155433c81490afa14d418193d68afb19bc33c81ef1fd215545ef8bc70aaa15f233cc5550a0b14145db46738c4e507494780cc813704fc04d81d48c470dcc311466f8aaa2df2336c2ed1a4519ae449941e8aab155433581490a42086c69f8c651a4213f41768d2a8cd7086c10c85551fd22a9a333c38f174d01de049807726a5017e2e88d430d2e017a09dc337027510ee2a0843a8cc71b7c5954661a79e4a2433484428a67152c5b5426f84de14cc7a3426f84de4dd486c426f84de232488c465da7da1a0a32ccaed06362bba319c54b18b918460d793e883d70ffc8eb40bb83d602ec26940a38082028c308461382be4f7a308ca5f0baf086c55340a3844608642f4849501462eaa2e6c0970c6d14569e785148b3f09ec7854215842a2cc22aac21504362cc22a1c0d71a55145e2aa8d128a0b088457344d78b5e16ac5e944c18982320209dc29d070a04ec7cb820f07cd130628284c10082135c10d822115aa48140f78b8517020bfc5c144d796fe085458583850292463c26b8c8f18920bb4648450589820104282821b042a325c7f48b0a8a0b2dfc5c482211fd22b52260cc81008219442f484958a4222aa0f9c709243901060f980411931124e30b9376840f01641718135040e111e96f80fa87831b2c363850a83e707cc0208ccc8757134c27781ea83e701041e0865f19de167c69c87030a821c24695859d00ea2cc42d885e903e6126c24e8d211a2a31941d58d330c6615b43ab921c87570dfc677870307560e1c98b86d7182e09ec1ca824d063e4e2c14987e3112d0eae26181d70eae34fc768878d055a2274242851683e733bc38185410b62075c2f485ed10c2218c41788270eee1e8c1d58d3302861414690844903e63a6c90687610eae13042a1935483e733bc38185e9097a34541eb8493092a0a3c22381f30ead111e8ad93cf23d90eae41885410b62075c261878d276a34fc1eb83871a2a12f474d8619088e1124690869b0b9a4c5c1d584788b3f34ac1ca80751662194c4278567019e345460b824d18ca16c413d82910fc221140ad457b8a823442282c633096e1d5c90643c180820f0455380730a422cc21e0c041043e2a9a157c5c7055e0f0494a859f0c2614120adc5d7093a15ea020c04102b63202172c31b05c901060ad865d0442336c2eb86610cb2010458e8cd919c2022c2d6849b0a82315466185ed063618444354661844205bc58e465d82b6088c54840418cb2175c58e8cd919c2339424d8c5510b6095429a85370a7e0c3466e8cd7027a010232cc02d1639056e0ad82210cb201d458946598ca214842afc2211625056e0ad807504422c1c0ad865f00ea19741108b25168616b42af8b530baa19645a4455f80ea194c2588b490a6a157c583465d82b6197c03a82210cba16bc2d58b590c662d3232ec07516922c1c258865d0cb1197e1cd829d066e3ca232ccb530a82196232ec07516922c1c2588653210a14d432ccb250abf195457f415b8cb217a42af80eb00e608845268acb011605242a08709153615cc18d870302b519662af8073044229340a48ab7157e2b3c17f8ac48abf14842af44b18bae2d221e1c4b101c6114c0a683c28caf0dcc987465584f60e4418b824d02d21ffc40387db108a0a4c2f64075a48a3e5c06280bf00e9194e08b813f022e05cc04b81ce8ca301cc54242e58e060b92325c373160d18ce1c386f1262d0eae36b83aa89031d5c9ab427f85320de4400827f0fce4e1a237c3791d7e18ca219c0910262053213fc7330ffe20049f087a304fd0a5625b93aa850b025c0e2843284f34ca414a40af800a3cac057426d84da3faa06fcce31a7a31ec01d8d810902037c622423185c608c206fc03b031e11bc25b8323047609e43ff88010fb61f4c3d1883519760e4413d930f050a02d434580af096e058c58b8d77255a0f246b7844f05264d0c1cd80de8c3b48f430e907c890334f4622803b1b020c8c5c380fd08de2f7410b8acd090237046bb46478b6a0ab2319d321050917262e48f25222a09b486042a985522002237cc4518f6338c6b38379007611bc191827910021e8c01d8d0d1b0111be630823b18c211bc68e4475881a11d22b8c3570ae1189e008800d032117262e4826704e63cd22e4d14d04ca3dda135c5c904d609c4131914a84d7444413590be8b9346148688267225510362e4840d0c0917262038413082a3d3a243c0ed01f2000a23fcf651cca10047ab4475a8463d8a237cc951a7609ec23a4467801e4392230c10925f5107e7ce922f01f500de01b830087cb4b2c10542a783260a9a14bc093097a159c1f24245a3c646ec8fe813387e62aaa090cbbb08c1045e42780d908a501d603885910b1e082c104835f01c6114c03a8110807700ec69e81171fbe0a5a08bcc7b0266045c1c3803b262e1b5c34d93551aee34f4566841f24a2342418d82450ffe200c3ed8769271635f44278cbb019e0482122cd3d24a20dcc3118c448267045c1c3803b231e1202090c27b26860a4201dcd3d0076048410e813282b70d048c141338326045c6b38b5706661744045804f02923eb43038d090e1235f49b38d770ae61a64099854702b61e1c8c190a71aae091403e84bd0879107e14e907d02e2)) (q (ReplayFast.packedGroup 6 0x229c42288a51056228c3f486910dbe0a0c14a85331556159c8c04185815208f4044815b00ca0a5c0e88bd300ca0c0c5b78185053d074609e8561098a07dc82a81d1039e0d5c05f809305090a7e1938065060613342a586e50df20a7c397867d1556159c04e81cf0a1a442a14fc32706e6224444b87e710120a6615a83470c450a5e032823d015202240ad830302da05e40bb8ba702aa0e3c14c8fab17a61b94193837316de06149b98622852b127c2d683b709061614231423d843602247d6926502b602d40898cf104f202bc03281a317aa067c5de41a39f5a49940d18cf10d320a5a0cfc5ad093e0edc2a4819f10c617b42c285830479067e4138777033d0a0e373837304760c8c15a834701f909e610d80af00ca2f1a0fcc1f904670e3ca18415b811202bc032821b02b604f46789055016a2f7c5e38d0d0d22229441582e9179d056e10d8065283202bc18185e90922056c3ab86f927ae09e42f68bc717be08cc44e88a310822f5439986df1d9a05fc2618bd884f3218c3d18bdf0467343415f848d172106165cc823b16dd056e0578065011217a4046d265017e3eb409683890ba21cd40ee85e7011a1d4c43884511fce169a046cfad24ca04b42e8873503ba02342d384cb0da6095a057c0891fbe370411993eb00ca109c0898303015e313c6318c5d030a0ed43198278815f02247ef8dc104664fac213811300ca0c0c25b80af199a056c2f58185076a09e460784c91ff6202a13cc6e7106a4b8c27141858192032c213812d231e0d6425b822b0b9e0f4423d844f0052024c03c86bd0d8210fc27b8aaa82b708cc032808920b203246e08303030a056a057c30301120a5425b82331fbe03242138dc11996305411d80af0bd6132437c910b0656072486a42338112463c1b7842702263f7c6e080650606086c1198b7316f62ddc5ad86e7106a0c8c1f4423380ca086c26b82790466086c0328303172a186c5c2423385061b9c11988348507086c18184c116be0e443c7857d115109e610d806506062e645e98b8916de08ec191816910021f9c37282b884670c9c1f4422b9c4218dc07d421587323262098c16b02610226044821500ca02245db4173963a08ec57f416f80ca2df2054c06501510226032808882b73174607823b015d02a61818b9a8113086c28240658112019c0328d390112029c033822b00cb02a40ad804106f616c42ea806518ca348464c8541017209ec6958c17093608ec2f6926f0505056e11080a98baa019404480a706062d0c58e85ad0a821622033c84f01c6038403381730ac20a7c054406581120c0c0b7804102e201940ad8233196e0df43998b531a0e31dc7d081d7056108ce044816f060601040b8806503c62c941108cee82e3171c91e907d085a05c42cd80e1086604c413c802900ce025c664415b8bca05cc2b084c50a564cbc054851f26950196032816f16b2088469f4065811205bc119806502b634e4115c22116a5056e04480650e1212dc34d804102de08ac5988d2b18ca33bc0eb837b04f60a641ca85410e060c540ad93e11d363aa424e856d1a29056e2d8879d10c2223c0ad8729056e3452115c16f04560884592422b844201041878299072205bc5838169100208ac2bf8581272908ce1198c98856f1b5c157423382de157a054c4c50151022e3368c5c8113022c0448d328117022c0448311005a4afc0b78d211a5601041898d3e811702241888041005a05bc7d681130b5634e469083ad1a550226188802d02de08cc0448d7918ea35ac6b192bf05d902261888233196201047d69265022602d40458c750112340a119c311008200b40b78345087608cc15b8c7084670c440168345087616ac02083a502de3eb49328113016a022c62c8c71046631ba1a2c34506220104016816f0a060e9495f83910b561674288825d1ae114462d585108b3b09746b44503868a0c44020802d02de3eb49328113016a022c0448d070b5633f467d83ad88e61de42fa4345862200b40b783ad068a32a465082ff19690d166558ca7068a32f21d6c311008200b41d2816f1f5a499408980b5011632dc2d585371956329c1198c8c856f31f41898c6e8467126c2f688630fce209c11982b6811309ec1b8830f011205a415b88010dae1f4c96483ac89fb1b9428144b187222c4a0f1c54103c50c462588221062234ca258cb4d06230c449ee84b104420c0c6908c65199a1e042ce8d2b0f3e126c43184fd0bd9162e3818b2489630c449ee84b1210a2d4c91e85d306062c7429b858996862c1c5988b491626144624d85ed10d6202430444b186224f742588303163a152c5a18b07164a2cc45a48b13061e126c32a8168862314441884503862a4e2a0f1c31503c50c4618880410b12088464c85031a66421411081231a7e34e401ec5370079140e0208503044234cc0eb8d3f19de3194399883505630e5414c82b08b132cc4188804116260e4412e8b5886231874110831087bf0a6418a824e862301041bd84b70d360c4491e9085085a05c42cc8b170a4a02d40a683b50542044408993cb03e21e844208d33238234e2188c04119320dec6998cef18ca048c1ca829904f60c4469c907b06aa4c5c36b84fd062a190c2c587eb0b1220b41ef43118532305c188824e8cab4b142f6461d8caa12dc34d861c8cab2cc4115c04109622d245928b13160e) (q (ReplayFast.packedGroup 6 0x81458b423396fa08c61098b06845742940ff9030844b08945ca86df17310896370852c8447088c2a6889b23121c6c91142238dae217444d92130e42462a090c4750242088c302840b2359088e20b94028443008c6ab421f843e30f43708bf6843f1b7c3728bfa83f30dc40fc41418ade05020a8c4fd12b2054210dc0231b0108660118c44842b008c63d4209864e08ec14c415d99ba0b94661415b8a764b8c0ae403184ca00c2075c02326d5028e29d815c80e7008c65d406d8eaa1a7a025c0231a790106693802380da012c01180410446086c1108a4d14be2b2c0758521084e08c48428acf1522044c5628a9b064a056a020c041043e028a020cb3100960824020802300e62a9c0368d390462421469982cf19dd082601184a080e701cc69f42078e6a137a094c231025107de1c9866683eb12dc0bb41e98b162d4a0f1d3290a1a07d20f0d0812681076e04b80f901da08aa0e8c5fb023615da0d1c70319dd067e038820882df048c1df87808237046c08f8b2a82d7316c662823b1815051e5808b1504762bba09acc5717fe08ec65f40e782d60292051c023154d01b603680a301ce012c10c8223026a14845c74135804628fa073c0410147028c03685790a12086411180e7176e012c25b80231a6604a68c78355084e032410340e781ce01b2075cfdf0095039e10f82231661028e03682231a7e01b410f822300e7012c7ef8b3080db01b402580230bd2010424a8a5104362a22036c04b00e601b425b85e90eae012c21380c90a12008c56780a3028e04d42eb8a5f00b20b8c223812881470a8c2f486f91e4215cc370921a80e7008c27f406d8046012c7ef84fe8097008c03985d7004601cc051819f00da297c011807301d617a40258a85034607440b780e71ae60bdc29b832304aa29da0e8caa315922b041d3863d14dd068e5598ab5153a091c31e8a6882df17540118073159e068c24d8a9f14ea29ac19182548097008c039830304a249947d690890096168c05f80f3021608dc12c83391e3229ca036c02300e6028c0cf8a5f060601cc011805903a201b43288acf156e076c29a85eb048205bc25e800514f608ec0f08a6483b7008c0398059060607440368ab70ca22b3c181807303b6126c54f8a7503c312a412a41db8baa01cc42d8a7a83a30ce407585e904ae09441c492651f5a422498992b501ee03cc0f48709088a076c8be915f22de460c2048602834710d442d8a7680db03ac0398a81154629e4564806d074e2a5c13d8691053505be0398ab7156229ec0b78ace8147028c0208a50833f008c2aa418599320e54677417f8a8632620b7c5d502dd05de2e3823882db0dec173415d8b6a12b20adc5b5155105461b88232824b0e542cf41218a6a103208cc5b50b9502be1c9821481470a8c0514073832601ca018c3f9006102a60f08496812308ec19590cc811b0cac9dd408b84760cac86c40898a1a0eec0ea40658c4e073201ec0910399008e0548c65015202bc04480650606023439d80230d2200f4045815b0df2132408c85eb097a480c360920a8233056c26486f90ace4854360921a81172aac04581d110d1022e68688a51056229c4228691052a127c42d858d0bb202d47d58bae807b008c04680a901120194181803d02324f2c0454119813a09e2045c30300ca0224054808d0e7616bc0118d0d113a228c4208177007a216c176809d07e222943eb81e503261be42648119011634344518841114e1ccc22a8d24823305dc34883810b5e1ccc5c7822517622ebc0b687af0986116c3ba817f06a2369c144823b000100f60bb8aab0af64f02011c08d015202bc0328303198a3e8437088a30fd2008c555803d1a36046408981848233159c04e81d5039e05e419d403d813a0c0c04480af015201945d58023198a0e040f18ce7007a346409e90550ada083c0e7403d8b5e176445e85411f42228c3b48841113a20c437081d913721ccc156803d0986044c092811909b6345c22584850a32055c0ae81cd07d60c3440690fd0a1d008e66280231a2d0236054808906060234090819f0346159c0ad86f90992054425e91f3093634a20d1c0650152067c5da85d9024216b404680af01120c0c2f48aab0a2e127c2f68863104e1ddc0d18d3103a304f482a80c50965068e66584cd076e1b9437c84db0b0e119423182810eae471c0299124833f048404680a9015e02240328cf11f5a49940d18113016a067c5554121811a02a4057808900ca0c0c6628d1f19e23eb40d18d1902262aac60586e5065619f40908f9a811b02a4057808900ca0c0c0e881f7013a02345da8d37047a34c413cc13d20aa15b41a981cf041e0cea11ec1d9199612f426686e50df234a42d6849b089211cc74b861910c10236057808900ca17a4678808c83ef0c0c0328089015e02a40e88aab1a7e33c47d69265022602d40cfc19f1a6507466628d1f1a3633c47d693f31a32044c37285f5108e1dbc0c2cf9b181505be24f816e82ef17542ec8bb082df14fc42d416d971e2ec4373853708e102a610d80a902dd056e09e86ef03a241541e280bf08f902a610d823d011209e40ad8065060602a40c28d0d11461fa4348816d03a205dc5b583270dc208ec23741779a1a228c3f4828305fe2da20b6cd0d115220240b6817902ee2d8419d81551f561be40fb8b6b17420e3c31141f79a1a) (ReplayFast.packedGroup 6 0x1260538ab100922ce410e8d14814f355468a82211556178c4198cf5002a356417082e51aa501266aa82210b8a012467a84e30252491466b8aab062a178c0538d151aa614ec21980151ab104a60248cf50442171455883211556178c68a8c9b18d2005425f8d590bf209542ba81291a8d012668a8c25044217146aa83a9071201245de82171562491409e8fdf1f5a31a466b8d531a8e044c37285b30bea2abc7cd43a99aaa08846ac8aab10660ea45588cd70af201646a94495892a13dc832841720cd13de208840b20dd13ce76a819d1f1d06b69498017003206b2271cd550e0633d226fc4c3113a228c578861889af46f48778160895716f414185b50b720c446e082888897054c0e743a58eaa17da173c3a505d10a9e25981f309661cec3ab82a704320e2c0c0825908960f44167821d05ce09341b742cf868a093414142a7871603ac3848341232907ce39d81e5009e052416782a70ae61d5c07581f286ef0ddc1c082b888331a4410a41818bca038c0c0427f872a09fc0b444038dbe14ec7c4428581260a120f5c403083207ac2558f58861712d40b184f30615132e0ce8f02898b183ca2644c189264e3a1f7c53507dd12f632d937e8973069c0ce904c83a33c140ca8f168237074408d8b14811f0f2c85d808e80e7012c1c8807288971d5c1a09130859f112c16742a9872209ec1548168896700ec10d41b3872206ca256d18522e2117c7df426d84da3bac80382651fed09b61368ee704ce3b92136c27304d912ae20c83fd1edd11fe002941327463cb220cc40303d6104c1fd8f5a83d7105c20a81ea880711fc732841908064732254d18704ce44b2246c48d15ba08745d544a195be085c594449f88564a2a030c59100c1127619984b8835706ac78f434d869a3cea23dc39108610da623d84ab06d2219a24dc441045d125e605821d15e5125677c8efd08123c02083c1071885116e1778aab0e4a117c22c8fba84c7117c22c8fb31f3e098c7dd42efa2c645cc22d8fc0835f06bc177448d842e1232248c341059912361088b2683670e4c5ae41ab835606cc77a8f0104ce3bca14bc29b043a0a5a242c3a31679115e22b8bac8907008c218c5b5086111f61098afe88f712ac23d840b07e63d6a23dcf4f07fe466a23ac4532711080e05782028083035c020447381f2111c985423d88de08f2238c593102511be00d84c8847b482c912823d238d11a62e08095162e166c56d44658b264102231c1ed1f4d0bee17d8f7e88af33a46488c0d1a46191469244558c1649f2228cfef089714841d644478126025c0e081c701e603b401a443b816617320d1c1a31a71081e5a483d7167107ee2f181b68153013c2e285e30e6a3f7c9c6820724ca07ec0544437990a329464782e5193d10d62b28652857f00ec15f44338dbe16d422b440d8dc21b7c62843ef8ab61cfa1a8c2c503c50bb617183330095090612082ed04260d421f4c31706890f7e18f832487a309e41268324878b47f47ed845b23750a160df8284826747bc8eb813323590efe1bb8a66871f0ce418b82948067102c019838e82ef12d40bb402380462e1a01dc02300750eb601183ee874b008c312438f8046333a1c5c02325350df6011929686f7008c92843718046312a1b7c02315050d4e0118cb886a3008c5aa434f8046356a1a3c02319150d160118b208673008c67c4325804633b2189c0231a010c460118cae861f008c6bb4303804634d2113c023044d0bfe0118ba485ef008c5d942ed804634ea174c0231a390b9e0118a9885c7008c56642cf8046292a15fc02318f10ae60118c60856f008c53842b580463102158c02317d90ab60118be8853f008c603429b8046304a14cc02316590a5e0118afa852b008c61542898046328a141c023161d09e60118c9484a7008c5e5424180462f6a11cc0231acd04f67d5813d026215ac05f820f0b9a073a11bc07d00de10fa119c443087e06be2b481ae841334fc10b821d15c905ce2b185e104a5059e1e6828d008e3b7206fd1a1051a3f3a046c5c521d900962de80b91a1a1a4422488a5114e20ac3b684690f1607c200dc02302ce009400d803b19be2d3c6bd832724a622a440481691965006e0128167011a2d4c00d883319c20b8419381d7086e0dcc11c827b02d21ffc06f87830e6635fa06fcd0501fa33fa046c233004b008c06f8025011a20cca1482e102e6006c141827882e709040aec01b16b10236012883305c2006c0ae8ce4804b059c1448173011a0c9c25f821317be00543aa8957028215ac0128236811b2d643aa8957028214d42b58b4d0dca2ce4589832702d2200c3b4808d15fd05ce0b3828906e61b840b99253114622a43f488090412084c5b8417382ce0a24573839316260c9c0b48255207203f44008b430d162d343e9856b061602d40b9865685132c741098b9a850716f412e423396a6084c5ec420580462d5a0b3cc55040a08cc6bf80231afa2d4c929821311461fa425f8bd91066178c68381670c5635d2119c233040a31f213cc5e3106612fc0b38d0b07be35e2119cc550466093e01180de84672c1c92988a310820e2c45488090466178c25f8167064e0dc496d8cb084832d341728b24847b10245554239995a32d43178c88846f075c5ea8bcf178e0e2c2db824f089220f41a78618840b008c01d801b0465009634d80250a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x20421882b68147187c3a2408187220074218829680e709e41b7821d0a420a0a033c01d049e019c158827900e6197c1bd843080e7120c158406780ce044c1bb801d00e2012c1278067027e07bc00e847b02c2045c15a407182b61e42033c24f03de0074266807301020a7432f833702c202ec1cc843100ce0c0c06c8179039a0f9c079835903b5019e00e8377049e12dc0f78071099a16d40398081066e197c0b080bb073210c43c888a50fae228c42086df0532130c051853b09b6079c1da8dcf0d16019c01e8162817711ec17b4081864a0a7c1c8808080e701c41bb801d05b201cc14d82010dbe1e4444e88a30fb61da4092938b019e0c0c427843280e70e5416c85b504020e8a038c01d057211ec1564067803a133412780f3020a027404b816324760b4a024c1cd039e0c341f740358a42093a00ec30f003a093c0a48035047200ec033865f04360bb4039804880cf01cc2598201009349e40258419077d00d610c84b7049e052401d87570092019c0b8814304020cf407582050e1200d490690791f0e079c7f280c1018e01c40e7856d08160ffc20b91c923da4e7c188406780960be41024049849e179403382a70306205200ec24f029201240b0802700e60074056c03b04820ddc6868691114a22a43eb88090c4609e41738dce8093093c01d84b7009203cc08280ad0286037c1d981db01b204c4100833c815b093c0a488aa809300ec3ab824f029222ac02480570d7a0402024c24f029222ac0b084b721de094c02480ad09ae102c7bd40ad800e093c25b85c70d7a058c22684fb08f2031c05686810b4a4d0433480bb066e09da024d1ff23563db41fc804923aa47dc2b093b284a7093c0a4816121de12dc17983c9078e094c8ff80050d0619a4458425385e6093c0a4816121de22ac13786b3273e1a0c33480bb066e0c4c79b8f831ec20f4416784890426094a189c3ff062509be188833704dd0c4e9cf868321ea19a4132913886233dec20583ff237a479417993cf088108061be820105350bfe1c18381160d0be610e82e2828b0e6c21686070b1e082c91c817b01d20512100c37d07bd01063ed8041024907b63488015165d071617c8ac6829b159400d4133898a0f3a07ac59103da1a9c3164047808e08041e640df829a03d401a81cb038a027404b80df026610fc25f80612516080423780390df20b0e16182ff234e0fd48f942ff87f60fcc8d842c3a3b6467420391d0840316fc1004285813a11bc01c86f9037e476c20991d0837f0ff41fb91a681df11bc37c91b924220fd48f040df81f2027409981cb037e00d494580df066e025c0a680ef01ea07142ff806105fe00e43638709050a0c4410981e905850c4638481a30587111412242858e120a141098c16850b2be457684810c2504ce0e581bf013a04cc01a40df813a00d40df81cb01be04ce07c807b8bc2018403d844281bf00d40e580df097e018206fc097013a053407780350396071443e82ff251612fc3638285007204cc16180b501be466420491ca81bf0fdc1fe80de85ff16fc37942c3850a00e45e382bd8d820592142c481092a2f420a6c035039612d42ff8b330b32024c2e081bf038a07d42e6814d0d8206ea13bc33b073a0af4161836c83eb4f1c052833a81eb00d40e285c5246a0d5c87d81cb01ea02fc030828481df00d40df81cb038a03ba09bcb4507462d1a088cb5907462d32077c5e304160d7c9c4809701de114c0308110806b00d419b824e810310c418940358126025c04e8219037e07141868081026e0c9415c827907a2111413b87cb0fb60494067843301e600d209bc1c5037e086404e8093067600ec04b830d01020dec09b80f301da3e5c01a8b0503ea0d1410982fe83eb09341d088050f9e43bc13b413780760dc41a9843109560c441df81370d161a440fa828880030fc40004049881e0122208c4110091126624c8048892b153c024440b88160122204c4090091020e0418048882b105402444818a8a0122231c5390091101620280488803100402443ff87fe01221fec3fd00910fee1fd804887f30fe402443f787ee01221fac3f500910fce1f98048882f105c024441388260122222c67d009105be2dd816e83a312e40e844438aca118a08dc11b0bf505c632f817080c7018c25e4185a852061200ac01500750026004803a887f255c01d4315862a00ea1f1c39507c5010e2e290fb0086222a03bc1c7039601da203c407009110ce02082f6859b154402440d5a59e0b3406a940f03210f5e320927a83ab14a42d34189a13601242058f1480ff19d403f85e124fd048e25490d2813f303c577812317e101be03792df2482062200cc1d503520eb2008c0110032027a1dbc6750cd204a2072c01f00320392090c121088a01221d7c0490aea04821d4c45f219d092e02484951132092a1c4c3d70091046e0c9811a858f1be4163821f20bd0da62f192c126150cf6075848086430c8419a8331063e2a4a190c49d14c50c561c38755258d0216042804883d7110c0f5804884ff0bcc92a812884430bbc7dd84591f7904a621f83690091043e1db804881531564024c0491a29013e27284fa809308840278aab0092159442784bf00c20eba027d45700922aac110908519ea0c6c01680b1009e02a419e86f9021e395c64d8cd718d209fc6ac40b181623892053c5e10029) (ReplayFast.packedGroup 6 0x178c2fe85bf0b5217fc16a80150102148c98481290d6606a409b848f0e81049e00e84bf05aa178c02a80e924720e6c04c938902ae17f42df8081051a01142ff8535024e148c9849011201e0fe47744055808a007425f85ff0a6a178c2fe85bf05aa020407d80cf00aa42141cd820b02ae049e5a48b4d16862d4c2248499040e1daa033cb1100ce2c3204cc09915de0c7458f4099865e0c645764055803a011425f80fb01c6178c2fe85bf0b2217fc16a808100aa159457f81e90e12034404c806b06622cc207fc26907fe44da04cc1fd0326007411387ad2546159425f85e326120cec96081c903ea0a8c0b6824b08ea0404015812701fe0622035d1791e8a0ffc8b64055803a12fc20f80450bc617f42df82d5002a0eb41a0832100aa0eac095405580aa0bcc1908341075a061400e8045097e03ec2f185fd0b7e17fc16a8015010201ac18282d106be0d541eb845505ae04a202ac3210682007425f85e30bfa16fc2ff80810aea107c0c2804501f603842c882d5002a0154035830506be0d54a0684550da21382035c5bf06824fbc19085a928862cc409486bd036a121413e4055875a053c09582d11e3201ac3fa8054808b007425f85ff0bc617f42df82d5010203b40798039088e4e241069239268e141c1af838d073601142488b3106820c841ea85a904fa097458c4081803a178c0fd9327010203b40798099013a4e24106923909da0d7c1c6839b25960d04190935302b604445984163803a03b49c480f30bc6025459986c124b2058a040c01d0bc612ec0408095087205cc36386c103620d04190870903562bfc0f4917900163d148c5803304e6459417990d6835700742f18b330976068420e8952810300742f1932703f612ec04085c505aa052c19f82fd0d8e0eb40d58373066607440dd81450c0e02341a092f5046e0374179940c837706ec1d088010eee35a46bf8d7919ca16cc15941d1803a07ec2f193270976171417e833f075a06ac1b981bb06e60ccc1d088010f462b1c6868d6283770d241a58391048e13c41d38cb1197a11240dd41ab803a34fc1c08d39193234846998c1704f61a442dc803b0dbe01c49968ccd022602d41304081803a178c99381fb010215bc1d68aff16620dcc258832f02232d641d088010f4613aa040c01d0bc64c9c0fd84bb0bfe1b1c36081eb02424e641798111075a074425881ab15fa125c348808083570bcc00e80db03560d04230881683a32c9c57781ed03490446598801d0bc648f40c284bb0bfe1b1c0f59399024217e42d4932703f60744186811083a3036c57f41bb8bb6191a0dac2ef075208820d0c14b003a463c2138521034208320a5c01d27120c14074814a8363178c1cd9237041605ec1e141a99e8645d41ff916a834303b402d8128832b13cc0d381951dad066e0cd81a7032a3c4a0cdc4cb2095061e1088b7483070dd43254171a3e2473ca1590a081fb009c7ba40c786aa4aaa05ec01d210a170406383ad0b7e02f407e81710fea0f2c326880f00724fbc0d082f5035608ba0b8c3ad210a12340b0810f059a08bc0428f4d01f203cc15e85fe82db06bc1e584a30c92343a07ec01d0be617c484285c1018e0eb42df80bd091a058408780fd075a06bc3fa84a300724fbc0e882f5093505865ea8211042e2caa07ec3ad091a46ac24c80f5a1ce1282063c01d0aca05e419b80f503a502f62e2801c81570cdc14e83e706aa00da051c3f923a9013e05e8a5f150a2a9c53d839105c60eb425a85c1261614d40cd8755159e013c3608a730376058c19886230862200c562876903f638941e484451596061c98a872c809f0b8c05e8a5f075a066c3aa8acf150a2a9c53d8373072212d42e0930b0bc6077c05a80c9018e02ac5268a9b0b7a0c6c05192db05e20e8c34588010dae2b143cf82af009e07c4003811308d902f653d8a85154e29cc0b08acf072605b45268aa705c60eb40648451017a2a4419182a901fa1a2c1858ac482db084c5534161954e0eb47ef82131499057e21584291e31056e1bc8c52827713a49e6412b829e0b1a08cc5630351045e60786df182904160828117204a0fec80e41178826100480c4105a046406c1fe902c8207407c81a83f7202d04068d491d307f23daa07bcf5f07e63da2078c56524cd018e247865b00c60a3c35240eb84920c1a060d2af0c2e197205dcd651ac60b9467d40ad803a17142f180f701e204aa040c5f90b520efc0d881b51ee101d6222825e80e708ec0b6404ba83a03ea020c5df08c6130c0af838904520e5a01dc38104760ca408f86e713be046201ac5db0515009e7b2845f1dbd008e179810321ee1fb200ec4b3009600ec127801d0cbe008c09d8215006a009c0568160803b00d41d6801d0b6a012c176821d0082008c1d14041842a012c01d8035049e051411c8255050500ee01a824f007612cc1bb804105d20ae417b86911a1a229413c87d704f60a1c173807503e501061be84b3003a16d41bd83a2807700ec0398035049e12cc04082e9064a0a6c68680411139020625981fd01020e2c1c78621042602d47cb83e902c10206259838104f60e6412a92db052a0ce43ff824d0fb60a4406b834e80e700ec0fe8035003a12cc158827900460a241a385b5062e019e34883be80770ae41c982bf003a10c415640358076086c025824f003a019c0398391006a)) (q (ReplayFast.packedGroup 6 0x4e0e980190242042426c4001803a0114000908500260eb421a884f067603b40784013805a08740094033993e33dc1268c2880270114690801d000242140c98321068212fc71285e3002a011401681e50026016c0198035036a1b041ea403585e600d202dc11b029e132482f40358c220b4ca0683e480270074000908503260c841a084bf1c4a178c00a80450df24d940098033036a4fbc06e8118806700740009085068212fc712802d03ca178c0749389041a48e41af936f26b1004e00e85e3002a011400084bf1c4a4d948428321068203cc13a81b480030074000804510660eb4016821d003a00040228833075a00cc0fd802d0bc6348400980151a7d004e6958d3308921ccc2dd81d7023a1b7c1dc803518bd000600e803303f6011401685e3002a000469f80130ade0eb46908d33023a1b7c1dc8c64802700cc00081a3003a178c00a8d3f0e1207ec25d8045005a17fc360800b0026302c68d8d1919ce0c7c20140138d223192000c0330e1200b400e85e3002a07ec25d804503ca075c02d81930026027400d856f0282198436386c103d6048493f82f30c9e182c9de83d309ba013409f809b02ae0c34033800b00d601bc00081e708be41c2000cf931f5e3edc7708dcb0c6a01740c5800080df11fc22f8faf1f6e0994770406b817635a2033c12105e6041c78f87130b91016e10e83ac8067007425f803280b3139c0944033808a00b40f2801d0bc600cc9c492390736016c09b801d00664e24273804500b60074170828d005a0794a0e80f30066178c91c839b00b2068c1b1820d2712077c1b082fb0e12005413f812902021b1c2ff930928f201ac06a824b0df211bc04f80ff1f09016e00e85e3006648e41b0805b01f611cc04b85930166067a02cc01d0bc600cc91c839b06be08349c4802d03ca016407980d30a0e016c9a9801a80b300742f1803324720e6c9c48045005a079407d805905c204da02cc02d03ca011400e803301f6507402c85e324720e6c1af820d27120a3409083af261251e499d801a80b300742f1803324720e6c1af820d2712005401681e50d8e17f42ff85bf261251e42ba80c1003500ce00e8045005a079407680e901c60384068805905c2019c00d812f00de1b1c3fa86bd0496079c7718fd71fc200cc7e4406f8bc604a40f593ef02da4b02033c0451a4200742f18059247a03a43848067034634ac24c8fd480b3034407480ed008a00b41d6806f043a348469584991dba01640428c1080df01141d6802d043a019e022802d1a4202e4632405ba71203ec008806e80b33b747e5808507123032022c01d0bc60254360806700b600742f18015005a061402c8c091a1610c40228d0280b3007425a85e3012a016400a805b030a02340b186c7005a0dfc599831b07421ffc3ed80ad010232f42188045196102b602d801d030a178c00a802d188e16f41d18c3f008b0b84022408d986e33f46b88cab0c460cc421887ff1ad6023471287031ad9026661a8c3307463894618408d8fde0bac1f083bc810309ec12681250526033c9c48f7f26120d3202dcc17003a12d40b185e3012a1b1c59985c100b60bf40c090850aca111412c8341064245c406d8f3f0816458202dc02d003a178c00a8d3f0b7a025425a81630d821b1c2e08059166614d402d81a30e1202040fd833f064219ac36f8d32810311148fe8f7907fe478ca2180d12711016602c8c6480cf421402dc1b102b5016600e85e3012a00b400a84c7096a058c36385c100b22ccc02d923d002615bc21181852526096409482f317d615bc29a8331088a3c641d083690392200c2988d0e80b700b410e8a7a80b300742f18b33005a0794632814d008b0874027402d803a011458380ad05aa389c0a586c1005a109c290805b12a500b60228c65008a31340228c6f003a011458380ad05aa1b04363814b1c4e0204a21805900ce4c240588181005a05f41d8832102aa06d2040c01d008a2c1c05685c50bc600540fd833f05fa0eb41998081003a011458385c5015a0bf416a86c70296389c2f181450c0e0234984912100fa4bd411b80dd04665032040c18f037616e420682f0808b00742f18081008a12d404a8b330132052ca2186c703410266040801d0bc6011404a8b330a6a02643608b3102b607a4095415b8bc62ccc1cd842d1066082c2ba817b02ed04ae2588aff024f111431183310575026600e85e3008a12d48428e25030a00545988055969a2d642188afe808b020400e84bf008a1b1c02a842f0296510c0338e25030200b40be83b102aa010c09440678296007402c8f7f26121714384806705c20524190818d03c64d1478c810700d5019e00e85c50aea0ec4239812880b3421441980590ae9015602286c7003a020402a9085073610b44199293246e0eb40768aff010a2d4c22282071eb5015659884b1003a178c00a805516122c445868ae9062e16e40334055966200742f1801500aa2bf4579865904a90156598833102d220043d180551a1a2d0a02ac15d0039011600e85e3002a12fc16a85fd0b5216fc02a80b5008a2c2c5978b2703da09ec331932c808b00742f1805501d248e41af820d271212fc2ff82d5008a0eb40e181bd26760532022c01d0bc60154074923907360e349c484bf0bfa16fc040828d008a0b540c98099024e04ac09bd243031a0332095c01d097e) (ReplayFast.packedGroup 6 0xcdc14e804900f2199403dc0c708a901e619b829d0cba1a0c1aa934f037a0c02025c249076e04a49c983dd009501de03c804a804f06f410790fa801f10242088f6680170eb4005800f004e00742e181cb0aca15ac2b7833b00920e1c04784bf0eaa00c409440498d8e1af493a4027804e0eb4005800f003a15942b5856f0a6a0004024807700f601f43488b0701020004043821317a9021e2dc810f09860712040c39f17ce10c4639407d80ee0004040807d16a2084c5eb408180022f541098b4a80fb00045ef821315fa2c8c3228b1080f70eb400e800f0ad615940058027009201dc000807b1682084c5e2407b875a0074007856b0aca002c013804900ee31bc0008183061a168403d8bd508622d9a03dc3a110021e8c98c8213167901de0008d3f00ee1a4468d8bab19ce34646058645086d01de62f8c5d18ae2dd45f18645189101765838691164d01260e481cb003a15942b581c30ade14d402e8077166201dc69f82ff1a7e16f4024808100fa01ec607408199ce346428d86df24c2212a03ecd3f0b7a01f403d8c5c80fb34fc2de807b19d61c0c1f18c9280f7130c08786df06b501262de8c111a5a1b7c222804880ef0c34109807716a22bf45a58b23088a18c203bc39300ee18e459e4077872616d41df405d8392072c00e85650ad6070c2b78535061a00045ea805d00ee2b8457282e515ad01de000807703ee2f5c5b78b7b174e1c0c09340778b6e000436f8049077e11140d9405d800234fc5d88ad916c62e7417f85bd088a1c0c36f872b0ebe1d1a013c00b004e0072007c01d0016003c013c4510675003e00583ad00ba009c00e84bb1f4e170c2d485970b2a0b7c23280610bc206dc04e830d0002145436386c102420bcc03b81a500f600cc2e48277282e04ec007823480f70614000805504262f541d18bde80ef06140008c2f182e060c03b823116b501de1d088010f460154686821316dd01be389806e806734fc01986df18b900ce34886df1a31009e00e805d0bc2005402e800b075a01dc013801d0bfe389418680df0d8e1b0412d818502420bcc0d2807b182d009e00e85ff1c4a0c3406f86c704b6061409082f3101e0a341e5864900fa11fc78f85c90826105478080271e621354019407d80f634fc605869117c501ee0008183074220043d1847d17aa2d6c98c8b6e80ef12fc00e405d801600741d6807b097e0172035d29301a2012a02ec001003a037c2ff806b00ba0f3403b407b801600741d684bb013a01ec305807d00ca10f203ec07b0c16007425d809d0c7e01940f5407b8002007425d809d0bfe01ac03b83d300bb000419d814300ba073a03bc6c7024101ae007800d0c4e073c097833a80cf182c032d27f280e012a01ac03522e50176339846b01f500d67a0840b22c500be00c880f0241004e09690fa801700741d680010026002c07680f301f20274049802f0b8600543aa9265087e166c949856b007200d400d80650d7a01ea01ac1c7012e0e1c9a6842100ed00be9178093013a03e4076801d006a17fc35b86c7252600bc3848d6d19fa30dc381836b195500be082870923ea122c247802f0826477a01ac09d01f203cc076801d0002071c2b590fb007200d4253800300ce006c02e845680cf4d3c16993bd0d05017635e801d0ad614d40f0846f028e00fc0b581b50932134406b9028807f00045ea8b7517562e3c5d8810f098605ba01ac01d000203e404e80f3038e43ec2b58039006a00fc0328d4b030a060c02e821302220cc432c405d96c2116c5e3403f830a007400080f9013a48bc07981c721f615ac01c803501da000c02e803f00ca006c16993650d9a019c0f4810704260f041358263178d019e0c18709048a019c830811103ce3f0a033cb6104e2084c32c40658e12348422b81a3078a12648d483f723a500fe00086b70d524da430686f5007d017638480010cee4ef435b803f85a608f201ac01d01e6071c87d856b038248bc049809d01f203b418483ed0c164ef4252800305a6006c23781a3026a464485882db22b1005e5fe8c0902a230fa005c001075a007400980350ade15ac01f84bf001604a401885ef0be6001c1ec929301a24cdc00b80fb0c2e185406681dd035900fe1e6880f00c900c600e84bf252603447f99337002e003407d86cd019a4244228908104ad002e00e83ad006a15bc00993b3075a1d8c363805d039a0f5c269801d075a01740e683d70d8e00d42b7856b0fea1af43b184bf002600c43848107185e002c22c91c88063001401f806b00ce0a8c01885c300f707843a5406b8c6a18ec8d2403f800a50bc01f8f4a80cf133c11f87b30f7621b49a480871e1a3cb47ab885f1e7500c637c821f1d2e428c7b491d11d2a450401891a680bb1b1c00e83ad006a15bc2b587f50ec612fc009800108d603ec339845104a21be438483ab043e041c0808045808a46741ff8f52808b102c07b4035802600741d6800103a60064084819100fa12fc43e802d8d8e07aa009c3ad003a159425f887d0d8e004c01681d3003207ac090852701ba088a016c0d9003a159423280ed01e602742e6807b0166141c8a24013803a159443e86c10d8e1adc12d84bf004238942f080150002022400980ed01e6027403d8039005a06d461781230a16400c2478b3a805b2d840168213064e0cc4575402d8df2132416187990445))) (q (q (ReplayFast.packedGroup 6 0x1a7c0048699097e4994079812909f2350c87b8003032610fc2ba8fad00260d0c0af401f8032002c00080030037087457340198006085c0054017842e0ccc5be8b8b04aa2f1a009c01d220603cc25f875504ae094434c930100be0b2c1db8f188017007c00e8017015e002c00181590bba076425f817f0026319464c8d331a56080c690853d09861ea43d387ab23ce0f6c3ef88511a7e4c7428c85a30912377200bc003003e084459840138016000c00e806d0a42319460b8d331a7e00ec666400b803a16fc001801f042214240c985471662319460b8149066a33341a181e3047602442438569010a3c6a001c04f0042007400185c1096a3e9c009801b001615ac0008315021a006400b821300a9005e5ea843117bd004e010801d0016013c2b5856f0006170425a8fa7000207742288fdf231e109c064801306ae0d541ae8113038e07240de85ef01f612bc36380d1089e04a487080db0602087c00b8c0503f22fe2010c01d0016013c2b5856f0006170425a8fa7000200840ee918f084e0324009835d038e07242f780fb095e1b1c068844f0252438406d8c168043008400e800b009e15ac2b780030b8212d47d3853500020c5469f873305fe2edc5988d391a6634ac0bf81d90b7a1e3436f80710082137c0898cef01e60cdc01e4021803a002c027856b0006170425a8fa7199a305c1958028802712d406580c908d1002e027801d0006002c2288012803f00045db4013803a12d42ff8465166617047d38001087e1b043638023162e03cc0f584f90026060c086801906ce0e8440087a3003e01541098bdf0f222f5200fc0570286139c0e7401988fa2dc2009cc17003a170425a8fa70bfe1b1c59986c1162e03cc0f584f901d21194011800104da05fc5db400b803a000c25a85ff08ca2ccc2e08fa7087e1b043638023162e03cc06481eb0036155c27c8d3f0016015c3dc93370926305c78f847f0b92105420987131ef1002e26486f90b92304404f8071181d000e00e83ad0016006400184bf0042004c00e802701e6048402680cd003e00940bc8e25089500960138013004203cc090804d265202d400d81eb024200742ff8061273210fc36085571a7e0194305849307a618042808113004a06942e4805d0e7a07c43d288a910163332012cc0b004a3032013c02100260074000843f004e03b409081eb005a00c4076801d00c2000423380650c16124c28083d28063004c0108027003a00040768121005a006c0f5805100d603b409080dd087e34fc0f5939900a6155c00e85ff0d82018400080e51a4201940a98d2b09ea16fc01280311e3d0096577802517c500c60d2806f0b9100b60bc8e25039e13740728152804f03ec04e80df004e144c0bc928a804f007403080270bc219fa013c09701be027400e8061004e011c1e781330372182c3ca8306804f037c00e843f08ca0084009802d02620b7401384c109261e54050402d813a0a140774029999a34e46328b3100e634ca013c0ed0875004e0098021803a12fc9504013802600742e281e3027a000401384bb00420aac2ff812103d61a6403f802901d2031423b820f07a6505c26286b7005a087c5b8822b006240fc38b9034806307fc85190ab212a018c857402d9e3e09b42e4822503fe1c748438f1104ca424a014c02101f643eca0381390659009e00e83b1097e0482009c01d01da03cc07c8097012613b4009846500520d640594003803a12fc00e83ad0ad615bc00c800b0002000c01883ad001600640168037003a15940138175000615bc02c801d0aca15ac2b781e1113200fc35e8bb908dd00de00e8565004e006c0e181bd02ea000c2b5856f0d8e00dc094824b0492505404f860b04863c6201bc003003a15942b5804508de00da022c01d0bde005201bc01d0ad615bc1e586490c1606bc363856500360112016c3ad00160064001801d0aca15ac2b7802d006e17bc3638129035e0f341d883cb001a006c3058649002a11bc022d3930b92305a01bc3ad001600640168003003a15ac2b78001006e04a40f086bd177200fc112821f008a01241f983ff1ea901267b0840b233d011609484ef000a3db413280a3213244cc0ff83dd202900fe02291d11ed20fe48d34037803a15ac2b7800100630f34146846701f500b600e802d0b8a15bc2b282490062072491a87b90ae1003e2e4800e806300742b78565049200c2007c00f1eee47ec20591b8801f003c01b91c5083644d40319016806f10242088f68801f003c8df40318f720c1a016c01d0ade15940358003803a15942b5856f0a6a03b407980df01260eec0e081c70072000c87d801b028e00fc016803706c201240258031061203aa025d2b3054a0c1a018c46f0df200c408181ff215101263aa801508e21664052843a80631be423781bf020607fc84e402d803a15942b780f3038e43ec00d856b0a6a00fc01c80ed06ca0a842e680b30b3611c424f80150d8e1be4237817f0205006600583ad0032024c01681c1038e02aa016c09301f203cc076801d00c2119401685cd025e039a016c337053a02cc1b0835926a606e497b4019875a002c00e84510062007425f801d0bfe00b419b81d302ea006409f8179247e01ac83f806707a500c61d6800b066e0a7400e84510ade15ac2b293ef097e012c0248129006201dc3aa83ed0ce201ea024c56b0ade) (ReplayFast.packedGroup 5 0x97c598400b800600040b0800b0411001e0038002800b000c0028007866a004a002c005003e00742b1800303261b0400b4005800a007c00e855d0ac6178400181930002003400d802103ba17142fe800700461adc3638341068604a414e910321da0e1428e9399016a03a405f82c505920754007838d004a12640138d3f0dbe348a013c0030002009c0d2821708ba2f541d18bcc804f002400e8c310b660262012c129273211fc08b821716b62d743108b6e8047029c00e4021803e00840018193003a0d0c3aa927480430034002801b003a15742b18003032600040b08209021e08bc042800b1ea201d402e401b801a001400f801d0aba158c2f080030326000400883410686058411780bd002a043c2fe82090d8e002c222825f00ba46da005c2170015003600e855d0ac6009c00e80030326007c1a08563068602f400686c71791003600e80030326007c1a08563068602f4002855d0bc200040949399091a440c87692fd0bfa03a41a882c90d6e003c01181a50066085c5ea86df1789001600e855d0ac6000c00083b1091a00742b1855d079642ec00f80210582128c15183b10c1618a41e6802b001a0a3401c87f50006009400d8005005202140418197047e1ecc94e8877006201a47e8802d23f100c629a8171005a3e642918fca805b08b41408b07016e04541f540298582001485d803902ce3d9c14081e7160d006e00e85630006006c20b83fd0052148c016845f033500b6291819480533b6c22f8f5c803700742b18003003603f2012c01d0ac6000c0c98001045e4e4c04281a508fe117c76a4021884a000a00fc01d0aba158c00180210fea00e49f784a3079a0f2c85d828d001a182c3248025095a00a479d8199080a007a014c4171db2117c7a0402580064e4c06d8c2917ea047c372905e804300742ae85630bc2000c000802522ba0084013810f00220582013c003000200a2012c00300020094013802980221232013c0030326000424c801101e900960018025004e000c0c98001003a08bc2e285fd0d8e1b0401a84591e72105c8b04027810a3ce420484591e7e1af47a040258006000400e848d0b8a17f43638023010a3cfc2048f388047302c10b8b6680433cec8ae819d07f2425c00fc52322d1006e0d3819d20de41241ff852320d9006606484270186042c87840118006064c00e80f30022010a00bc341068602f45e44013982e0ccc001400b843a11ec56a40098006002c10b80090002006a004c00300160004004801d00322dc408681930862005c5ea8b7d0192109c290830b21e60d0c5cd86c101150026000801916e2142400f8001003200745ef82510eaa)) (q (ReplayFast.packedGroup 3 0xc000800b1a7e01740c3869109190036003868b000a00742f084bf0556000c000800d01e6389401c848d01520592006c005003a12fc2ff801d097e00142f0800303261b1c2fc8e25005e0d0c05e8340800f001400e85e1097e17e400e85bf000a00742f084bf05560e940018193000208240b0822f0bfe0cd436086c70aa61b7c907917f242a14bc845914704ce441a002c01d097e0074002855d0ac617840018193000e00341a1800f0022005437c800b00b500460018193001e0004117400f8006064c00080110031003600280070a420c5400e855d0ac6000c0068c17043a2bfa006c003000211140058d3f02c2) (q (ReplayFast.packedGroup 1 0x410b8bd8800f00140048d38800b00742f08005166600742f0800d036e001400e85e1097e0aac0018193000208bc0038005003a178425f82ab074a) (ReplayFast.packedGroup 0 0x1c00280090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32051 : (runProg 6 (evenMask 217) (s32051,get4 s32051 0) p32051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7094 u64 64),(R u1 Z3 1)⟩,⟨(R u16 Z730 16),(R (R Z4618 u63 63) u127 127),Z7808,(R u16 Z730 16)⟩,⟨Z1826,(R Z5353 u84 84),Z1826,Z1826⟩,⟨(R Z2487 u80 80),Z6224,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z141,Z3813,Z7311,Z141⟩,⟨Z1114,(R Z4973 u87 87),Z1114,Z1114⟩,⟨Z1975,(R (R (R Z5520 u63 63) u87 87) u127 127),Z1975,Z1975⟩,⟨(R u120 Z2660 120),Z6584,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4150,Z7544,(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5091 u86 86) u96 96),Z1407,Z1407⟩,⟨Z2185,Z5688,Z2185,Z2185⟩,⟨(R u60 Z3002 60),Z6758,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z556,(R Z4370 u87 87),Z7715,Z556⟩,⟨(R u29 Z1509 29),(R Z5226 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2301 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,(R Z6877 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7144 u64 64),(R u65 Z29 65)⟩,⟨(R u16 Z793 16),(R (R Z4670 u63 63) u127 127),Z7835,(R u16 Z793 16)⟩,⟨Z1848,(R Z5377 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z6368,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3875,Z7372,Z194⟩,⟨(R u93 Z1292 93),(R Z5005 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2051 u56 56),(R Z5553 u87 87),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2803,Z6632,Z2803,Z2803⟩⟩,⟨⟨Z476,(R Z4196 u86 86),Z7562,Z476⟩,⟨(R u60 Z1423 60),Z5133,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2223,(R (R (R Z5724 u63 63) u96 96) u127 127),Z2223,Z2223⟩,⟨(R u60 Z3068 60),Z6800,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4450,Z7741,(R u16 Z572 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5251,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,Z6950,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7174,(R u65 Z62 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4905 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1868,(R Z5403 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4071,Z7498,(R u72 Z277 72)⟩,⟨Z1345,Z5036,Z1345,Z1345⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6684,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z500,Z4235,Z7609,Z500⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5163,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2248 60),(R Z5753 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3180 u64 64),Z6834,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z600,(R (R Z4522 u96 96) u103 103),Z7761,Z600⟩,⟨Z1749,Z5278,Z1749,Z1749⟩,⟨(R u109 Z2357 109),Z6076,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,Z6987,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,Z7246,(R u1 Z99 1)⟩,⟨(R Z988 u87 87),(R Z4939 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,(R (R Z5459 u86 86) u96 96),Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6535,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4104,Z7525,(R u72 Z328 72)⟩,⟨Z1374,Z5067,Z1374,Z1374⟩,⟨Z2161,(R (R Z5642 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u60 Z2959 60),Z6729,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z533,(R (R Z4314 u86 86) u87 87),Z7691,Z533⟩,⟨(R u93 Z1490 93),(R Z5196 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,Z5800,Z2272,Z2272⟩,⟨Z3323,(R Z6855 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4558 u103 103),Z7784,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1791,(R (R Z5314 u84 84) u86 86),Z1791,Z1791⟩,⟨(R u109 Z2409 109),Z6148,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,(R Z7030 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7102,(R u1 Z15 1)⟩,⟨(R Z772 u80 80),(R Z4630 u103 103),(R Z7814 u64 64),(R Z772 u80 80)⟩,⟨Z1830,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2505 49),Z6256,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3825,Z7315,(R Z163 u8 8)⟩,⟨Z1120,(R Z4980 u96 96),Z1120,Z1120⟩,⟨Z1983,(R Z5526 u87 87),Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z6598 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4158 u103 103),Z7548,(R u65 Z434 65)⟩,⟨Z1411,(R Z5103 u87 87),Z1411,Z1411⟩,⟨Z2189,(R (R Z5701 u63 63) u127 127),Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),Z6768,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R Z4402 u87 87),Z7720,Z560⟩,⟨(R u93 Z1536 93),(R Z5233 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),Z5964,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7149,(R u65 Z34 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4691 u63 63) u127 127),Z7844,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1852,(R Z5383 u84 84),Z1852,Z1852⟩,⟨Z2522,Z6376,Z2522,Z2522⟩⟩,⟨⟨Z218,Z3879,Z7385,Z218⟩,⟨Z1316,Z5012,Z1316,Z1316⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5560 u87 87) u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z6647,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z481,(R Z4210 u96 96),Z7582,Z481⟩,⟨Z1427,(R (R Z5140 u96 96) u103 103),Z1427,Z1427⟩,⟨Z2236,(R (R Z5730 u96 96) u103 103),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),Z6807,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4467 u63 63) u127 127),Z7746,(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3464,Z6954,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7182,(R u65 Z66 65)⟩,⟨(R Z934 u86 86),Z4915,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u45 Z1873 45),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2556 113),Z6496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4080 u96 96),Z7513,(R u72 Z288 72)⟩,⟨Z1349,Z5045,Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5603 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6700 u64 64),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z504,Z4248,(R Z7617 u64 64),Z504⟩,⟨(R u29 Z1475 29),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,(R Z5762 u103 103),Z2253,Z2253⟩,⟨Z3195,Z6839,Z3195,Z3195⟩⟩,⟨⟨Z607,(R Z4534 u96 96),(R Z7768 u64 64),Z607⟩,⟨Z1756,(R Z5286 u103 103),Z1756,Z1756⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3506,(R Z7000 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7256 u64 64),(R u1 Z103 1)⟩,⟨Z997,(R Z4943 u84 84),Z997,Z997⟩,⟨Z1949,(R (R (R Z5472 u63 63) u86 86) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4119 u63 63) u127 127),Z7532,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1383,(R (R Z5074 u84 84) u87 87),Z1383,Z1383⟩,⟨Z2170,(R (R Z5655 u96 96) u103 103),Z2170,Z2170⟩,⟨Z2978,Z6737,Z2978,Z2978⟩⟩,⟨⟨Z539,(R (R Z4327 u86 86) u96 96),Z7697,Z539⟩,⟨(R u93 Z1497 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2279,(R (R Z5816 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3333,Z6860,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4587 u63 63) u127 127),(R Z7793 u64 64),(R u16 Z685 16)⟩,⟨(R Z1813 u103 103),(R (R Z5322 u84 84) u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,Z6160,Z2435,Z2435⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7119,(R u65 Z21 65)⟩,⟨(R u16 Z778 16),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7820,(R u16 Z778 16)⟩,⟨Z1834,(R (R Z5367 u84 84) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2509 113),Z6280,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3859,Z7323,(R Z167 u8 8)⟩,⟨(R Z1169 u24 24),(R (R Z4990 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1996,(R (R (R Z5534 u87 87) u96 96) u103 103),Z1996,Z1996⟩,⟨Z2754,Z6612,Z2754,Z2754⟩⟩,⟨⟨Z455,Z4164,Z7552,Z455⟩,⟨Z1415,(R Z5113 u87 87),Z1415,Z1415⟩,⟨Z2204,(R Z5711 u96 96),Z2204,Z2204⟩,⟨(R u60 Z3054 60),Z6773,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,Z4422,Z7730,Z564⟩,⟨(R u29 Z1555 29),Z5238,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z6903,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7155,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4705 u63 63) u127 127),(R Z7850 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R (R Z5390 u84 84) u103 103),Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4052,Z7395,(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5020 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u72 Z2069 72),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u120 Z2871 120),Z6656,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z489,Z4220,(R Z7587 u64 64),Z489⟩,⟨(R u60 Z1431 60),(R (R (R Z5147 u63 63) u96 96) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2240,(R Z5736 u96 96),Z2240,Z2240⟩,⟨Z3105,Z6812,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4510 u63 63) u127 127),Z7751,(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),Z6032,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3472,(R Z6958 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7205,(R u65 Z70 65)⟩,⟨Z959,Z4924,Z959,Z959⟩,⟨(R Z1920 u103 103),(R Z5436 u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z4088,Z7517,Z314⟩,⟨Z1356,(R Z5057 u84 84),Z1356,Z1356⟩,⟨Z2150,(R Z5609 u103 103),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6711 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z509,(R Z4262 u84 84),Z7623,Z509⟩,⟨(R u29 Z1480 29),Z5181,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2257,Z5772,Z2257,Z2257⟩,⟨Z3208,Z6843,Z3208,Z3208⟩⟩,⟨⟨(R Z614 u80 80),(R Z4547 u96 96),Z7773,(R Z614 u80 80)⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨(R u109 Z2365 109),Z6115,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3527,Z7010,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7270,(R u65 Z117 65)⟩,⟨Z1004,(R Z4947 u84 84),Z1004,Z1004⟩,⟨Z1961,(R (R (R (R Z5487 u63 63) u86 86) u103 103) u127 127),Z1961,Z1961⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4126 u84 84),Z7536,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1391,(R Z5078 u84 84),Z1391,Z1391⟩,⟨Z2176,(R Z5664 u103 103),Z2176,Z2176⟩,⟨Z2991,Z6748,Z2991,Z2991⟩⟩,⟨⟨Z544,(R (R Z4338 u86 86) u103 103),Z7706,Z544⟩,⟨(R u29 Z1501 29),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2290,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2290,Z2290⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩,⟨⟨Z696,Z4593,Z7798,Z696⟩,⟨Z1818,(R (R Z5341 u84 84) u96 96),Z1818,Z1818⟩,⟨Z2472,Z6192,Z2472,Z2472⟩,⟨Z3574,Z7086,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7137,(R u65 Z25 65)⟩,⟨(R u16 Z784 16),Z4656,Z7830,(R u16 Z784 16)⟩,⟨Z1838,(R Z5373 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2513 113),Z6360,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3866,Z7354,(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z4997,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127),Z2031,Z2031⟩,⟨(R u120 Z2771 120),Z6620,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z469,(R (R Z4186 u63 63) u127 127),(R Z7556 u64 64),Z469⟩,⟨Z1419,Z5118,Z1419,Z1419⟩,⟨Z2211,(R Z5718 u96 96),Z2211,Z2211⟩,⟨(R u60 Z3061 60),Z6793,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z568,(R Z4438 u103 103),Z7734,Z568⟩,⟨(R u29 Z1567 29),Z5245,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,Z6924,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z7165,(R u1 Z42 1)⟩,⟨Z883,(R (R Z4730 u63 63) u127 127),Z883,Z883⟩,⟨Z1864,(R Z5397 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,(R Z4062 u86 86),Z7493,Z267⟩,⟨Z1333,(R Z5029 u103 103),Z1333,Z1333⟩,⟨(R u120 Z2073 120),(R Z5579 u87 87),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6672 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z496,Z4226,(R Z7604 u64 64),Z496⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5156 u63 63) u127 127),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2244,(R (R (R Z5742 u63 63) u96 96) u127 127),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6829,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R Z4517 u96 96),Z7756,Z593⟩,⟨Z1733,(R Z5269 u103 103),Z1733,Z1733⟩,⟨(R u45 Z2337 45),Z6064,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,(R Z6970 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7209,(R u1 Z89 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4929 u103 103),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1936,(R (R (R Z5453 u63 63) u86 86) u127 127),Z1936,Z1936⟩,⟨(R u49 Z2587 49),Z6524,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4096,(R Z7521 u64 64),(R Z321 u8 8)⟩,⟨Z1360,(R Z5062 u96 96),Z1360,Z1360⟩,⟨Z2156,(R (R Z5624 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u60 Z2947 60),Z6720,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z519,(R Z4276 u84 84),Z7630,Z519⟩,⟨(R u93 Z1486 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2262 60),(R (R Z5788 u63 63) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4552 u63 63) u96 96) u127 127),Z7778,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1786,(R (R Z5302 u63 63) u127 127),Z1786,Z1786⟩,⟨(R u45 Z2386 45),Z6132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,Z7017,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R Z7292 u64 64),(R u65 Z127 65)⟩,⟨(R Z1015 u24 24),(R Z4960 u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1971,(R Z5501 u86 86),Z1971,Z1971⟩,⟨Z2628,Z6570,Z2628,Z2628⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4138,Z7540,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1396,(R Z5082 u84 84),Z1396,Z1396⟩,⟨Z2180,Z5675,Z2180,Z2180⟩,⟨(R Z2995 u124 124),Z6754,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z548,(R Z4352 u86 86),Z7710,Z548⟩,⟨(R u29 Z1505 29),(R Z5217 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2294 u124 124),(R (R Z5852 u63 63) u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,Z6872,Z3357,Z3357⟩⟩,⟨⟨(R Z721 u80 80),Z4603,Z7803,(R Z721 u80 80)⟩,⟨Z1822,(R Z5346 u84 84),Z1822,Z1822⟩,⟨(R Z2483 u80 80),Z6208,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3595,Z7090,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7096,(R u1 Z4 1)⟩,⟨Z750,(R (R Z4619 u63 63) u127 127),Z7809,Z750⟩,⟨Z1827,(R Z5354 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2490 49),(R Z6230 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z150,Z3816,Z7312,Z150⟩,⟨(R Z1116 u24 24),(R Z4974 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,(R (R Z5521 u87 87) u96 96),Z1976,Z1976⟩,⟨(R (R Z2678 u84 84) u124 124),Z6588,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4152,(R Z7545 u64 64),(R u1 Z415 1)⟩,⟨Z1408,(R Z5097 u86 86),Z1408,Z1408⟩,⟨Z2186,(R (R Z5692 u63 63) u127 127),Z2186,Z2186⟩,⟨(R u60 Z3009 60),Z6759,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,(R (R Z4378 u87 87) u96 96),Z7716,Z557⟩,⟨(R u29 Z1510 29),(R (R Z5227 u87 87) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2302 45),Z5942,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R Z6880 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7145,(R u65 Z30 65)⟩,⟨(R u16 Z796 16),(R (R Z4671 u63 63) u127 127),Z7840,(R u16 Z796 16)⟩,⟨Z1849,(R Z5380 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z6369,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,Z7374,(R u1 Z195 1)⟩,⟨Z1307,(R Z5006 u96 96),Z1307,Z1307⟩,⟨(R Z2052 u8 8),(R Z5554 u87 87),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2806,Z6636,Z2806,Z2806⟩⟩,⟨⟨Z478,(R Z4198 u87 87),(R Z7563 u64 64),Z478⟩,⟨Z1424,Z5136,Z1424,Z1424⟩,⟨Z2224,(R (R Z5725 u96 96) u103 103),Z2224,Z2224⟩,⟨(R u60 Z3072 60),Z6801,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,Z4451,Z7742,Z573⟩,⟨Z1659,Z5252,Z1659,Z1659⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,Z6951,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z7177,(R u65 Z63 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4910 u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1869,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z4074,Z7499,Z282⟩,⟨Z1346,Z5040,Z1346,Z1346⟩,⟨(R u45 Z2084 45),(R (R Z5597 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6688 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z501,Z4236,(R Z7611 u64 64),Z501⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5164 u63 63) u127 127),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2249,Z5756,Z2249,Z2249⟩,⟨(R Z3181 u64 64),Z6835,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z601,(R (R Z4524 u96 96) u103 103),(R Z7762 u64 64),Z601⟩,⟨Z1751,Z5280,Z1751,Z1751⟩,⟨(R u109 Z2358 109),Z6080,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3501,Z6990,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,Z7248,(R u1 Z100 1)⟩,⟨Z991,(R Z4940 u84 84),Z991,Z991⟩,⟨Z1945,(R (R Z5462 u86 86) u96 96),Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z6536,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4114,Z7528,(R u72 Z331 72)⟩,⟨Z1377,Z5068,Z1377,Z1377⟩,⟨Z2162,(R (R Z5646 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u60 Z2961 60),(R Z6730 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z534,(R Z4318 u86 86),Z7692,Z534⟩,⟨(R u93 Z1492 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,(R (R Z5801 u63 63) u127 127),Z2273,Z2273⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4560 u103 103),Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1799,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1799,Z1799⟩,⟨(R u109 Z2412 109),Z6152,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3543,(R Z7033 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7103,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R Z4631 u103 103),(R Z7816 u64 64),(R Z773 u80 80)⟩,⟨Z1831,(R (R Z5364 u84 84) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3830,Z7316,(R Z164 u8 8)⟩,⟨Z1160,Z4981,Z1160,Z1160⟩,⟨Z1984,(R Z5527 u87 87),Z1984,Z1984⟩,⟨Z2734,(R Z6600 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4160 u103 103),Z7549,(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5104 u87 87) u96 96),Z1412,Z1412⟩,⟨Z2197,(R (R Z5707 u63 63) u127 127),Z2197,Z2197⟩,⟨(R Z3049 u124 124),Z6770,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z561,(R Z4403 u87 87),Z7721,Z561⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5234 u63 63) u87 87) u127 127),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2308 45),Z5968,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7151 u64 64),Z35⟩,⟨Z830,(R (R Z4692 u63 63) u127 127),(R Z7845 u64 64),Z830⟩,⟨Z1853,(R Z5385 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6380,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7389,(R u65 Z221 65)⟩,⟨Z1321,(R Z5013 u103 103),Z1321,Z1321⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R (R Z5565 u63 63) u87 87) u103 103) u127 127),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2867 120),Z6648,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z483,(R Z4212 u96 96),Z7583,Z483⟩,⟨(R u60 Z1428 60),(R Z5141 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2237,(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),Z2237,Z2237⟩,⟨(R u60 Z3076 60),Z6809,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4468 u63 63) u127 127),(R Z7747 u64 64),(R u16 Z578 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5259 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),Z6024,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z6955,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7183,(R u65 Z67 65)⟩,⟨Z936,Z4916,Z936,Z936⟩,⟨(R u45 Z1886 45),(R (R Z5426 u86 86) u87 87),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z4083,Z7514,Z291⟩,⟨Z1353,(R (R Z5046 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2133,(R Z5606 u96 96),Z2133,Z2133⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6704,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z506,(R (R Z4250 u63 63) u127 127),Z7618,Z506⟩,⟨(R u29 Z1476 29),Z5176,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2254 60),(R Z5763 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,Z6840,Z3205,Z3205⟩⟩,⟨⟨Z611,(R Z4535 u96 96),Z7769,Z611⟩,⟨Z1759,(R Z5287 u103 103),Z1759,Z1759⟩,⟨(R u109 Z2362 109),Z6095,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3508,Z7001,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7257,(R u1 Z104 1)⟩,⟨Z998,(R (R Z4944 u84 84) u103 103),Z998,Z998⟩,⟨Z1951,(R (R Z5473 u86 86) u103 103),Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z6548,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4120 u63 63) u127 127),Z7533,(R u72 Z383 72)⟩,⟨Z1384,(R Z5075 u84 84),Z1384,Z1384⟩,⟨Z2171,(R Z5656 u96 96),Z2171,Z2171⟩,⟨Z2979,Z6742,Z2979,Z2979⟩⟩,⟨⟨Z541,(R (R Z4328 u86 86) u96 96),Z7701,Z541⟩,⟨(R u93 Z1498 93),(R Z5201 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2281,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2281,Z2281⟩,⟨Z3335,Z6861,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4588 u63 63) u127 127),(R Z7795 u64 64),(R u16 Z686 16)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5326 u63 63) u84 84) u86 86) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u16 Z2453 16),(R Z6168 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7122,(R u65 Z22 65)⟩,⟨(R u16 Z780 16),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7821,(R u16 Z780 16)⟩,⟨Z1835,(R (R Z5368 u84 84) u96 96),Z1835,Z1835⟩,⟨(R u113 Z2510 113),(R Z6292 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3860,Z7326,(R u72 Z172 72)⟩,⟨(R Z1170 u24 24),(R Z4991 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1998,(R (R Z5535 u87 87) u96 96),Z1998,Z1998⟩,⟨(R Z2755 u56 56),Z6616,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,Z4170,Z7553,Z459⟩,⟨Z1416,(R (R (R Z5114 u63 63) u87 87) u127 127),Z1416,Z1416⟩,⟨Z2207,(R Z5715 u96 96),Z2207,Z2207⟩,⟨(R u60 Z3055 60),Z6774,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z565,(R Z4426 u96 96),(R Z7731 u64 64),Z565⟩,⟨(R u29 Z1556 29),(R Z5239 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z5990,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z6915,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7158,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4706 u63 63) u127 127),(R Z7852 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R (R Z5391 u84 84) u103 103),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z6408,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z4054,Z7490,Z244⟩,⟨Z1328,Z5022,Z1328,Z1328⟩,⟨(R u120 Z2070 120),(R Z5572 u87 87),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6660,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z491,(R Z4222 u103 103),Z7589,Z491⟩,⟨(R u60 Z1432 60),Z5148,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,(R (R (R Z5737 u63 63) u96 96) u127 127),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6813,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4511 u63 63) u127 127),Z7752,(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),Z6036,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,Z6961,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7206,(R u65 Z71 65)⟩,⟨Z960,(R Z4926 u96 96),Z960,Z960⟩,⟨Z1924,(R Z5441 u86 86),Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z6516,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z315,(R Z4092 u103 103),Z7518,Z315⟩,⟨Z1357,(R Z5058 u86 86),Z1357,Z1357⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z6712 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,(R Z4266 u84 84),Z7625,Z510⟩,⟨(R u29 Z1483 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2258 60),(R (R Z5773 u63 63) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩,⟨⟨(R Z616 u80 80),(R Z4548 u96 96),Z7774,(R Z616 u80 80)⟩,⟨Z1763,Z5296,Z1763,Z1763⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨Z3528,Z7012,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7271 u64 64),(R u65 Z118 65)⟩,⟨Z1005,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1005,Z1005⟩,⟨Z1962,(R Z5488 u86 86),Z1962,Z1962⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4130 u86 86),Z7537,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1393,(R Z5079 u84 84),Z1393,Z1393⟩,⟨Z2177,Z5666,Z2177,Z2177⟩,⟨Z2992,Z6750,Z2992,Z2992⟩⟩,⟨⟨Z545,(R Z4343 u86 86),Z7707,Z545⟩,⟨(R u29 Z1502 29),(R Z5209 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2291 u124 124),Z5841,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,(R Z6868 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z718 u80 80),Z4595,Z7800,(R Z718 u80 80)⟩,⟨Z1819,(R Z5342 u84 84),Z1819,Z1819⟩,⟨Z2473,Z6196,Z2473,Z2473⟩,⟨Z3578,Z7087,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7138,(R u65 Z26 65)⟩,⟨(R u16 Z787 16),Z4666,(R Z7831 u64 64),(R u16 Z787 16)⟩,⟨Z1845,(R (R Z5374 u84 84) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2514 113),Z6365,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3868,Z7360,Z182⟩,⟨(R u29 Z1261 29),(R (R Z5001 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2032,(R (R (R Z5550 u63 63) u87 87) u127 127),Z2032,Z2032⟩,⟨(R u120 Z2774 120),Z6623,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z471,(R (R Z4187 u63 63) u127 127),Z7557,Z471⟩,⟨(R u60 Z1420 60),Z5122,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,(R Z5719 u96 96),Z2212,Z2212⟩,⟨(R u60 Z3062 60),Z6795,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z569,Z4442,Z7735,Z569⟩,⟨(R u93 Z1591 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z6946,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R Z7166 u64 64),(R u1 Z43 1)⟩,⟨Z894,(R (R Z4731 u63 63) u127 127),Z894,Z894⟩,⟨Z1865,(R Z5398 u84 84),Z1865,Z1865⟩,⟨(R u49 Z2532 49),Z6424,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4063 u86 86),Z7494,(R Z269 u8 8)⟩,⟨Z1335,(R Z5030 u103 103),Z1335,Z1335⟩,⟨(R u72 Z2074 72),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 Z2877 120),Z6676,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z497,Z4227,Z7606,Z497⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5157 u103 103),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2245 60),(R Z5745 u96 96),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,Z6831,Z3158,Z3158⟩⟩,⟨⟨Z594,(R Z4518 u96 96),Z7757,Z594⟩,⟨Z1734,Z5272,Z1734,Z1734⟩,⟨(R u45 Z2338 45),Z6068,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,Z6982,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,Z7240,(R u1 Z90 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4931,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1937,(R (R Z5455 u86 86) u96 96),Z1937,Z1937⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z322 u8 8),Z4099,Z7522,(R Z322 u8 8)⟩,⟨Z1368,Z5063,Z1368,Z1368⟩,⟨Z2157,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2157,Z2157⟩,⟨(R u60 Z2949 60),Z6722,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z522,(R Z4280 u84 84),(R Z7632 u64 64),Z522⟩,⟨(R u93 Z1487 93),(R (R Z5193 u84 84) u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2264,(R Z5791 u103 103),Z2264,Z2264⟩,⟨Z3318,Z6850,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4553,Z7779,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1787,Z5305,Z1787,Z1787⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3536,Z7025,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7307,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4965 u63 63) u86 86) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R (R (R Z5502 u63 63) u86 86) u127 127),Z1972,Z1972⟩,⟨(R u60 Z2643 60),Z6572,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4146 u96 96),Z7541,(R (R u72 Z401 72) u80 80)⟩,⟨Z1400,(R Z5083 u84 84),Z1400,Z1400⟩,⟨Z2182,(R (R Z5679 u63 63) u127 127),Z2182,Z2182⟩,⟨(R Z2996 u124 124),Z6755,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,(R Z4362 u86 86),(R Z7711 u64 64),Z550⟩,⟨(R u29 Z1506 29),(R Z5220 u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),Z5855,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,(R Z6873 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z722,Z4604,Z7805,Z722⟩,⟨Z1823,(R Z5350 u84 84),Z1823,Z1823⟩,⟨(R Z2484 u80 80),Z6212,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,Z7091,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7099,(R u1 Z5 1)⟩,⟨Z767,(R (R Z4620 u63 63) u127 127),Z7810,Z767⟩,⟨Z1828,(R Z5357 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2494 49),(R Z6232 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z161,Z3818,Z7313,Z161⟩,⟨(R Z1117 u24 24),(R (R (R Z4978 u63 63) u87 87) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1978,(R Z5523 u87 87),Z1978,Z1978⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4154,Z7546,(R u1 Z420 1)⟩,⟨Z1409,(R Z5100 u86 86),Z1409,Z1409⟩,⟨Z2187,Z5696,Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6763 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R Z4382 u87 87),Z7718,Z558⟩,⟨(R u93 Z1532 93),(R Z5228 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3376,Z6881,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7146,(R u65 Z31 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4672 u63 63) u127 127),(R Z7841 u64 64),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1850,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,Z7380,(R u1 Z200 1)⟩,⟨Z1310,(R Z5007 u96 96),Z1310,Z1310⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5557 u87 87),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2810 u56 56),Z6640,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z479,Z4202,(R Z7565 u64 64),Z479⟩,⟨Z1425,(R (R Z5137 u63 63) u127 127),Z1425,Z1425⟩,⟨Z2225,(R (R Z5726 u96 96) u103 103),Z2225,Z2225⟩,⟨(R (R u60 Z3073 60) u64 64),Z6803,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z574,Z4462,Z7743,Z574⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z6952,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,Z7180,(R u65 Z64 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4911,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1870,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4078 u96 96),(R Z7500 u64 64),(R u72 Z284 72)⟩,⟨Z1347,(R (R Z5041 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u109 Z2110 109),(R Z5599 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2883 120),Z6692,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z502,Z4246,Z7612,Z502⟩,⟨(R u29 Z1471 29),(R Z5165 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),Z5759,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3182 u64 64),Z6837,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z605,(R Z4527 u96 96),Z7763,Z605⟩,⟨Z1753,Z5283,Z1753,Z1753⟩,⟨(R u109 Z2359 109),Z6084,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R Z6991 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7249,(R u1 Z101 1)⟩,⟨Z992,(R (R Z4941 u84 84) u96 96),Z992,Z992⟩,⟨Z1946,(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2603 113),Z6538,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4116,Z7529,(R (R Z352 u87 87) u103 103)⟩,⟨Z1380,Z5071,Z1380,Z1380⟩,⟨Z2164,(R (R Z5652 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u60 Z2962 60),Z6734,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z536,(R Z4319 u86 86),Z7695,Z536⟩,⟨(R u93 Z1493 93),(R Z5198 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,(R (R Z5806 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3327,Z6857,Z3327,Z3327⟩⟩,⟨⟨Z671,Z4566,(R Z7786 u64 64),Z671⟩,⟨Z1800,(R (R Z5317 u84 84) u86 86),Z1800,Z1800⟩,⟨(R u109 Z2421 109),Z6154,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,(R Z7036 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7106 u64 64),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z4642 u103 103),(R Z7817 u64 64),(R Z774 u80 80)⟩,⟨Z1832,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3854,Z7317,Z165⟩,⟨Z1165,Z4984,Z1165,Z1165⟩,⟨Z1986,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1986,Z1986⟩,⟨Z2743,Z6604,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z4162,Z7550,(R u65 Z441 65)⟩,⟨Z1413,(R Z5106 u87 87),Z1413,Z1413⟩,⟨Z2198,(R (R Z5709 u96 96) u103 103),Z2198,Z2198⟩,⟨(R (R Z3050 u124 124) u127 127),Z6771,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z562,(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z7722 u64 64),Z562⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z5976,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R Z6900 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7152,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4703,Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,(R Z5388 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3915 u86 86),Z7390,(R u65 Z226 65)⟩,⟨Z1322,Z5015,Z1322,Z1322⟩,⟨Z2067,(R Z5566 u87 87),Z2067,Z2067⟩,⟨(R u120 Z2868 120),(R Z6650 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z486,Z4218,Z7584,Z486⟩,⟨(R u60 Z1429 60),(R Z5143 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,(R Z5732 u96 96),Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),Z6810,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4470 u96 96),Z7748,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5260 u96 96) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),(R Z6026 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,Z6956,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7187 u64 64),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4920 u63 63) u127 127),Z941,Z941⟩,⟨(R u109 Z1905 109),(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z6504,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4084,Z7515,(R Z298 u86 86)⟩,⟨Z1354,(R (R Z5050 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2136,(R (R (R Z5607 u63 63) u96 96) u127 127),Z2136,Z2136⟩,⟨(R u120 Z2887 120),(R Z6705 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z507,(R (R Z4251 u63 63) u127 127),Z7620,Z507⟩,⟨(R u29 Z1477 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2255,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2255,Z2255⟩,⟨Z3206,Z6841,Z3206,Z3206⟩⟩,⟨⟨(R Z612 u80 80),(R Z4536 u96 96),Z7770,(R Z612 u80 80)⟩,⟨Z1760,(R Z5290 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2363 109),(R Z6100 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3510,(R Z7008 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7259,(R u65 Z115 65)⟩,⟨Z999,(R Z4945 u84 84),Z999,Z999⟩,⟨Z1957,(R Z5474 u86 86),Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4122,Z7534,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1385,(R Z5076 u84 84),Z1385,Z1385⟩,⟨Z2173,(R Z5658 u96 96),Z2173,Z2173⟩,⟨Z2989,Z6743,Z2989,Z2989⟩⟩,⟨⟨Z542,(R Z4332 u86 86),Z7703,Z542⟩,⟨(R u93 Z1499 93),(R Z5203 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2283,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2283,Z2283⟩,⟨Z3337,(R Z6862 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z688,(R Z4590 u103 103),(R Z7796 u64 64),Z688⟩,⟨Z1815,(R (R Z5335 u84 84) u87 87),Z1815,Z1815⟩,⟨(R Z2456 u64 64),Z6180,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7129,(R u65 Z23 65)⟩,⟨(R u16 Z781 16),Z4652,Z7824,(R u16 Z781 16)⟩,⟨Z1836,(R (R Z5371 u84 84) u96 96),Z1836,Z1836⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3861,Z7329,(R u72 Z174 72)⟩,⟨(R Z1172 u24 24),Z4992,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1999,(R (R Z5537 u87 87) u96 96),Z1999,Z1999⟩,⟨(R Z2757 u56 56),Z6617,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z460,Z4172,Z7554,Z460⟩,⟨(R u60 Z1417 60),(R Z5116 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R (R (R Z5716 u63 63) u96 96) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3056 60),Z6777,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4427 u96 96),(R Z7732 u64 64),(R u16 Z566 16)⟩,⟨(R u29 Z1564 29),Z5240,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z6916 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7160,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4707 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1860,(R (R Z5395 u84 84) u103 103),Z1860,Z1860⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z4055,Z7491,Z247⟩,⟨Z1329,Z5027,Z1329,Z1329⟩,⟨(R u72 Z2071 72),(R Z5575 u87 87),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2874 120),Z6664,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z492,(R Z4223 u103 103),Z7594,Z492⟩,⟨(R u60 Z1433 60),(R Z5149 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2242,(R Z5738 u96 96),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6815,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4512 u63 63) u127 127),(R Z7753 u64 64),(R u16 Z584 16)⟩,⟨Z1712,(R Z5266 u96 96),Z1712,Z1712⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,Z6963,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z7207,Z87⟩,⟨Z962,Z4927,Z962,Z962⟩,⟨Z1925,(R (R (R Z5442 u63 63) u86 86) u127 127),Z1925,Z1925⟩,⟨(R u49 Z2578 49),Z6520,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z316,Z4094,Z7519,Z316⟩,⟨Z1358,(R Z5059 u87 87),Z1358,Z1358⟩,⟨Z2152,Z5615,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z6714,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,(R (R Z4270 u84 84) u96 96),(R Z7626 u64 64),Z511⟩,⟨(R u93 Z1484 93),Z5185,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),(R (R Z5778 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3304 120),(R Z6847 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4550 u63 63) u96 96) u127 127),(R Z7775 u64 64),(R Z617 u80 80)⟩,⟨Z1765,(R (R Z5297 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,Z7014,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z7285,(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4958 u86 86) u103 103),Z1009,Z1009⟩,⟨Z1963,(R (R (R Z5493 u63 63) u86 86) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2617 113),(R Z6566 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4132 u86 86),(R Z7538 u64 64),(R u72 Z392 72)⟩,⟨Z1394,(R (R Z5080 u84 84) u103 103),Z1394,Z1394⟩,⟨Z2178,(R (R Z5671 u63 63) u127 127),Z2178,Z2178⟩,⟨(R Z2993 u124 124),Z6751,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z546,(R Z4344 u86 86),Z7708,Z546⟩,⟨(R u29 Z1503 29),(R (R Z5211 u86 86) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2292 u124 124),(R (R Z5842 u63 63) u127 127),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,Z6869,Z3353,Z3353⟩⟩,⟨⟨(R Z719 u80 80),Z4596,Z7801,(R Z719 u80 80)⟩,⟨Z1820,(R Z5343 u84 84),Z1820,Z1820⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨Z3589,Z7088,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7139,(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z4667,(R Z7832 u64 64),(R u16 Z789 16)⟩,⟨Z1846,(R Z5375 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3873,Z7367,(R u72 Z185 72)⟩,⟨(R u93 Z1281 93),(R Z5003 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R (R Z5551 u87 87) u103 103),Z2035,Z2035⟩,⟨(R Z2785 u86 86),Z6624,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z472,(R (R Z4188 u63 63) u127 127),Z7559,Z472⟩,⟨Z1421,(R (R Z5126 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2217,(R Z5720 u96 96),Z2217,Z2217⟩,⟨(R u60 Z3066 60),Z6798,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4443,Z7738,(R u16 Z570 16)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5247 u96 96),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,Z6948,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7169 u64 64),(R u1 Z44 1)⟩,⟨Z906,(R (R Z4732 u63 63) u127 127),Z906,Z906⟩,⟨Z1866,(R Z5401 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4064 u86 86),Z7495,(R Z273 u8 8)⟩,⟨Z1337,(R Z5031 u103 103),Z1337,Z1337⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6680,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z498,Z4228,Z7607,Z498⟩,⟨(R (R Z1462 u96 96) u124 124),Z5158,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2246,(R (R (R Z5746 u63 63) u96 96) u127 127),Z2246,Z2246⟩,⟨Z3175,Z6832,Z3175,Z3175⟩⟩,⟨⟨Z595,(R Z4519 u96 96),(R Z7758 u64 64),Z595⟩,⟨Z1735,(R (R Z5276 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u45 Z2339 45),Z6072,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3496,Z6984,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7241,(R u1 Z91 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4932,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1938,(R (R Z5457 u86 86) u96 96),Z1938,Z1938⟩,⟨(R u49 Z2589 49),(R Z6532 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4100,Z7523,(R Z323 u8 8)⟩,⟨Z1369,Z5064,Z1369,Z1369⟩,⟨Z2158,(R (R Z5637 u63 63) u127 127),Z2158,Z2158⟩,⟨(R u60 Z2950 60),Z6723,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z530,(R Z4288 u84 84),Z7689,Z530⟩,⟨(R u93 Z1488 93),(R (R Z5194 u84 84) u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2269,Z2269⟩,⟨Z3319,Z6851,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4556,(R Z7781 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1788,(R (R Z5306 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u45 Z2395 45),Z6139,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,Z7028,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z7309,(R u65 Z129 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4969 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1973,(R (R (R Z5508 u63 63) u86 86) u127 127),Z1973,Z1973⟩,⟨(R u60 Z2648 60),Z6576,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z406,(R Z4147 u96 96),Z7542,Z406⟩,⟨Z1403,(R Z5086 u84 84),Z1403,Z1403⟩,⟨Z2183,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2183,Z2183⟩,⟨(R Z2998 u124 124),Z6756,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,(R (R (R Z4366 u63 63) u86 86) u127 127),Z7712,Z551⟩,⟨(R u29 Z1507 29),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),(R (R Z5856 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3361,Z6874,Z3361,Z3361⟩⟩,⟨⟨Z724,Z4615,Z7806,Z724⟩,⟨Z1824,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1824,Z1824⟩,⟨(R Z2485 u80 80),Z6216,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,Z7092,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7101,(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R Z4625 u103 103),(R Z7811 u64 64),(R Z771 u80 80)⟩,⟨Z1829,(R Z5358 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2498 49),Z6252,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3823,Z7314,(R Z162 u8 8)⟩,⟨(R Z1119 u24 24),Z4979,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1981,(R (R Z5524 u87 87) u103 103),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6596,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4156,Z7547,(R u1 Z421 1)⟩,⟨Z1410,(R (R (R Z5101 u63 63) u86 86) u127 127),Z1410,Z1410⟩,⟨Z2188,(R (R Z5697 u63 63) u127 127),Z2188,Z2188⟩,⟨(R (R Z3047 u124 124) u127 127),Z6766,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R (R Z4390 u87 87) u103 103),Z7719,Z559⟩,⟨(R u93 Z1533 93),(R Z5230 u87 87),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z5960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3380,(R Z6883 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7147,(R u65 Z32 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z4690 u63 63) u127 127),(R Z7842 u64 64),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1851,(R (R Z5382 u84 84) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6371,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7381,(R u1 Z206 1)⟩,⟨Z1315,(R (R (R Z5011 u63 63) u96 96) u127 127),Z1315,Z1315⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R (R Z5558 u63 63) u87 87) u127 127),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6644,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z480,Z4203,Z7580,Z480⟩,⟨(R u60 Z1426 60),(R Z5139 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,(R (R Z5727 u96 96) u103 103),Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6805 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4464,Z7745,(R u16 Z576 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2328 109),Z6017,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,Z6953,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7181,(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R Z4913 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1871,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4079 u96 96),Z7512,(R u72 Z286 72)⟩,⟨Z1348,Z5042,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5601 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6696,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z503,Z4247,Z7613,Z503⟩,⟨(R u29 Z1473 29),(R Z5170 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2252 60),(R (R Z5760 u63 63) u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,(R Z6838 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z606,(R Z4528 u96 96),(R Z7767 u64 64),Z606⟩,⟨Z1755,(R (R Z5284 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u109 Z2360 109),Z6088,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,Z6994,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,Z7251,(R u1 Z102 1)⟩,⟨Z993,(R Z4942 u84 84),Z993,Z993⟩,⟨Z1948,(R Z5464 u86 86),Z1948,Z1948⟩,⟨(R u113 Z2604 113),Z6540,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4118 u63 63) u127 127),Z7531,(R u72 Z380 72)⟩,⟨Z1382,(R (R Z5072 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2166,(R Z5654 u96 96),Z2166,Z2166⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨Z538,(R (R Z4326 u86 86) u96 96),(R Z7696 u64 64),Z538⟩,⟨(R u93 Z1495 93),(R Z5199 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2277,(R (R Z5810 u63 63) u127 127),Z2277,Z2277⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z682 16),Z4584,Z7789,(R u16 Z682 16)⟩,⟨(R Z1812 u103 103),(R (R Z5321 u84 84) u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6156,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3564,Z7039,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7118,(R u65 Z20 65)⟩,⟨Z776,(R Z4643 u103 103),Z7818,Z776⟩,⟨Z1833,(R (R Z5366 u84 84) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3858,(R Z7319 u64 64),(R Z166 u8 8)⟩,⟨Z1167,Z4989,Z1167,Z1167⟩,⟨Z1987,(R (R Z5533 u87 87) u96 96),Z1987,Z1987⟩,⟨Z2753,Z6608,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z4163,(R Z7551 u64 64),(R u65 Z447 65)⟩,⟨Z1414,(R Z5110 u87 87),Z1414,Z1414⟩,⟨Z2199,(R Z5710 u96 96),Z2199,Z2199⟩,⟨(R Z3051 u127 127),Z6772,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z563,(R (R (R Z4419 u63 63) u87 87) u127 127),Z7725,Z563⟩,⟨(R u29 Z1554 29),(R Z5236 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z5980,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3386,Z6901,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,Z7154,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4704,(R Z7848 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1855,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4050,Z7392,(R u65 Z227 65)⟩,⟨Z1323,Z5016,Z1323,Z1323⟩,⟨(R u120 Z2068 120),(R Z5567 u87 87),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6652 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z488,Z4219,Z7586,Z488⟩,⟨Z1430,(R Z5146 u96 96),Z1430,Z1430⟩,⟨Z2239,(R Z5733 u96 96),Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),Z6811,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z580,Z4474,Z7749,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5261 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2332 45),(R Z6028 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3471,Z6957,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,Z7202,(R u65 Z69 65)⟩,⟨Z942,(R Z4921 u84 84),Z942,Z942⟩,⟨(R u109 Z1906 109),(R (R Z5432 u86 86) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z6508,Z2575,Z2575⟩⟩,⟨⟨Z300,Z4087,Z7516,Z300⟩,⟨Z1355,(R (R Z5056 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2145,Z5608,Z2145,Z2145⟩,⟨(R u49 Z2895 49),(R Z6708 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,(R (R Z4252 u63 63) u127 127),(R Z7622 u64 64),Z508⟩,⟨(R u29 Z1479 29),Z5178,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2256 60),Z5768,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3207,Z6842,Z3207,Z3207⟩⟩,⟨⟨(R Z613 u80 80),(R Z4546 u96 96),Z7771,(R Z613 u80 80)⟩,⟨Z1761,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1761,Z1761⟩,⟨(R u109 Z2364 109),Z6113,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3512,Z7009,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7266,(R u65 Z116 65)⟩,⟨Z1003,(R Z4946 u84 84),Z1003,Z1003⟩,⟨Z1960,(R (R (R Z5480 u63 63) u86 86) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4124,Z7535,(R u72 Z386 72)⟩,⟨Z1390,(R (R Z5077 u84 84) u96 96),Z1390,Z1390⟩,⟨Z2175,(R (R (R Z5662 u63 63) u96 96) u127 127),Z2175,Z2175⟩,⟨Z2990,(R Z6747 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z543,(R Z4334 u86 86),Z7705,Z543⟩,⟨Z1500,(R Z5206 u84 84),Z1500,Z1500⟩,⟨Z2286,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2286,Z2286⟩,⟨Z3339,Z6863,Z3339,Z3339⟩⟩,⟨⟨Z689,(R Z4592 u103 103),Z7797,Z689⟩,⟨(R Z1817 u103 103),(R Z5340 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2467,Z6184,Z2467,Z2467⟩,⟨Z3572,Z7085,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7134,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z4655,Z7825,(R u16 Z783 16)⟩,⟨Z1837,(R (R (R (R Z5372 u63 63) u84 84) u96 96) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6359,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3864,Z7345,(R u72 Z178 72)⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨Z2030,(R (R Z5540 u87 87) u96 96),Z2030,Z2030⟩,⟨(R u120 Z2762 120),Z6619,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z465,Z4184,Z7555,Z465⟩,⟨Z1418,Z5117,Z1418,Z1418⟩,⟨Z2210,(R (R Z5717 u96 96) u103 103),Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R Z6778 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z567,Z4435,Z7733,Z567⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,Z6918,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7162 u64 64),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z4056,Z7492,Z256⟩,⟨Z1330,(R (R Z5028 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6668,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z495,(R Z4224 u103 103),Z7603,Z495⟩,⟨Z1442,Z5152,Z1442,Z1442⟩,⟨Z2243,(R Z5741 u96 96),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z585,(R Z4516 u96 96),Z7754,Z585⟩,⟨Z1723,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1723,Z1723⟩,⟨(R u45 Z2336 45),Z6060,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,Z6969,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7208,Z88⟩,⟨Z982,Z4928,Z982,Z982⟩,⟨Z1930,(R (R Z5443 u86 86) u96 96),Z1930,Z1930⟩,⟨(R u49 Z2579 49),Z6521,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z4095,Z7520,Z320⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨Z2154,(R (R Z5616 u63 63) u127 127),Z2154,Z2154⟩,⟨Z2946,Z6715,Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4274 u84 84),(R Z7629 u64 64),Z512⟩,⟨(R u93 Z1485 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2261 60),(R (R Z5782 u63 63) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6848,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4551 u63 63) u96 96) u127 127),Z7776,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨(R u45 Z2384 45),Z6131,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,(R Z7015 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R Z7286 u64 64),(R u65 Z126 65)⟩,⟨(R Z1014 u24 24),(R Z4959 u86 86),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1969,(R (R (R Z5498 u63 63) u86 86) u127 127),Z1969,Z1969⟩,⟨Z2626,(R Z6568 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4134 u87 87),Z7539,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1395,(R Z5081 u84 84),Z1395,Z1395⟩,⟨Z2179,Z5673,Z2179,Z2179⟩,⟨(R Z2994 u124 124),Z6753,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z547,(R Z4351 u86 86),Z7709,Z547⟩,⟨(R u29 Z1504 29),(R Z5215 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2293 u124 124),(R (R Z5846 u63 63) u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3355,Z6871,Z3355,Z3355⟩⟩,⟨⟨(R Z720 u80 80),Z4602,(R Z7802 u64 64),(R Z720 u80 80)⟩,⟨Z1821,(R Z5345 u84 84),Z1821,Z1821⟩,⟨Z2482,Z6204,Z2482,Z2482⟩,⟨Z3591,Z7089,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7142,(R u65 Z28 65)⟩,⟨(R u16 Z790 16),Z4668,Z7833,(R u16 Z790 16)⟩,⟨Z1847,(R Z5376 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6367,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3874,Z7370,(R Z191 u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5004 u96 96) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5552 u87 87),Z2041,Z2041⟩,⟨Z2787,(R Z6628 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4194 u86 86),(R Z7560 u64 64),Z475⟩,⟨(R u60 Z1422 60),(R Z5127 u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2220,(R Z5723 u96 96),Z2220,Z2220⟩,⟨(R u60 Z3067 60),Z6799,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4444,(R Z7740 u64 64),(R u16 Z571 16)⟩,⟨(R u16 Z1612 16),Z5249,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2322 109),Z6004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z6949,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7170,(R u1 Z45 1)⟩,⟨Z907,Z4904,Z907,Z907⟩,⟨Z1867,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4070,Z7496,(R u72 Z275 72)⟩,⟨Z1344,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5587 u96 96),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2880 120),Z6682,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z499,Z4234,Z7608,Z499⟩,⟨(R (R Z1463 u84 84) u124 124),Z5160,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2247,(R (R (R Z5752 u63 63) u96 96) u127 127),Z2247,Z2247⟩,⟨(R Z3179 u64 64),Z6833,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,(R Z4520 u96 96),Z7760,Z599⟩,⟨Z1736,(R Z5277 u103 103),Z1736,Z1736⟩,⟨(R u109 Z2356 109),Z6074,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7245,(R u1 Z92 1)⟩,⟨(R Z986 u84 84),(R (R Z4936 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1940,(R (R Z5458 u86 86) u96 96),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4102,Z7524,(R Z325 u8 8)⟩,⟨Z1370,(R Z5065 u103 103),Z1370,Z1370⟩,⟨Z2159,Z5638,Z2159,Z2159⟩,⟨(R u60 Z2958 60),Z6725,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z531,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7690,Z531⟩,⟨(R u93 Z1489 93),(R Z5195 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,Z5797,Z2270,Z2270⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4557 u103 103),Z7783,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,(R (R Z5312 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u45 Z2397 45),Z6140,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,Z7029,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7310,(R u65 Z130 65)⟩,⟨Z1102,(R (R Z4971 u87 87) u103 103),Z1102,Z1102⟩,⟨Z1974,(R (R Z5510 u87 87) u96 96),Z1974,Z1974⟩,⟨(R Z2651 u56 56),Z6580,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4148 u96 96),Z7543,(R u1 Z408 1)⟩,⟨Z1406,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1406,Z1406⟩,⟨Z2184,Z5687,Z2184,Z2184⟩,⟨Z2999,Z6757,Z2999,Z2999⟩⟩,⟨⟨Z555,(R (R (R Z4367 u63 63) u86 86) u127 127),Z7713,Z555⟩,⟨(R u29 Z1508 29),(R (R Z5224 u87 87) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2300 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,Z6876,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z729 16),Z4616,(R Z7807 u64 64),(R u16 Z729 16)⟩,⟨Z1825,(R (R Z5352 u84 84) u96 96),Z1825,Z1825⟩,⟨(R Z2486 u80 80),Z6222,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,Z7093,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32051 ok32051)
