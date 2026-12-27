import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s22370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008901984982138926) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1135001672419491884) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 8560262104693537964044) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 9076897071433748742214) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 110511187370117) (lf 1144052854756982908) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681343016) (lf 117659958689846) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332287348809) (lf 738671705970737172) (lf 53332287348809) (lf 53332287348809)) (lf 3375377)) (node (node (lf 117108525670547) (lf 8265006121918684200988) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104750432842235930) (lf 1107993268392067099) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 17114603743) (lf 1062939679261065252) (lf 17114603743) (lf 17114603743)) (lf 3375437)) (node (node (lf 972878684850667656) (lf 116558836432926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933166964745) (lf 7969876220142187741192) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1098986069003108400) (lf 15503777959) (lf 15503777959)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 105558351306816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 7822284274044454305838) (lf 57728186064937) (lf 57728186064937)) (node (lf 102762974708232082422267924) (lf 738668407435853838) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1040507)) (node (node (lf 5167620109) (lf 7084333434206809341976) (lf 5167620109) (lf 5167620109)) (node (lf 101167217803412) (lf 1008911876090347584) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709622493337) (lf 8707691946493453205524) (lf 123709622493337) (lf 123709622493337)) (lf 3309861)) (node (node (lf 84022336846697872777953286) (lf 6346436652957855711262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2089119) (lf 6124958618387998687240) (lf 2089119) (lf 2089119)) (node (lf 1990885) (lf 8707755005684329529380) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 2080612377) (lf 783718699374067752) (lf 2080612377) (lf 2080612377)) (node (lf 128106595147913) (lf 8707908112678497615880) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1108015258624950320) (lf 68726792233005) (lf 68726792233005)) (lf 734173611149213724))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 138550143057966) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1761367) (lf 1098956382188994574) (lf 1761367) (lf 1761367)) (lf 14093889002893577404510)) (node (node (lf 5301985295) (lf 138548666662936) (lf 5301985295) (lf 5301985295)) (node (lf 16577388711) (lf 9372081002112122585152) (lf 16577388711) (lf 16577388711)) (node (lf 1728715) (lf 9076536757075279380502) (lf 1728715) (lf 1728715)) (lf 3244337)) (node (node (lf 7896026202252887867526) (lf 6715398556030482104350) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 6789140484234552836104) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1044926379994775590) (lf 7047258149) (lf 7047258149)) (lf 3309923)) (node (node (lf 319523) (lf 117659019165736) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 7305586270103599759372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503584176538450182190) (lf 8707836081472738623544) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 783715955963707422))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 9076689875064563744782) (lf 135804116164807) (lf 135804116164807)) (lf 17248821441)) (node (node (lf 401417) (lf 8264898035527627112476) (lf 401417) (lf 401417)) (node (lf 106115288719541) (lf 17046683726) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 9076861016248450646038) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 5973155865) (lf 7822284265248361283614) (lf 5973155865) (lf 5973155865)) (node (lf 8412670172895966150788) (lf 1044909887320358920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8707908129171172032550) (lf 7449944167) (lf 7449944167)) (lf 3277173)) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 1098955282677366796) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 9002983993249698086980) (lf 16577896691) (lf 16577896691)) (lf 1134996726899245086)))) (node (node (node (node (lf 1138821) (lf 1135002774548742190) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 9298167914032467279916) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430134419) (lf 8707908114877520871436) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 9445777919608686968920) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 900812293645844612) (lf 8264843990133075312664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 8560027921910960783380) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 99516071190661) (lf 918820091125661724) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074925) (lf 5239505895649074839560) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1153011673150652452) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1946329101) (lf 123155906297886) (lf 1946329101) (lf 1946329101)) (node (lf 57729259970569) (lf 9445615746041636225032) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1044943972181000240) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 9371810776238875213870) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704470319301) (lf 9445471634152094990350) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658288700)) (node (node (lf 95118293049477) (lf 7527136356769936703512) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098979476296204436) (lf 8265096213702441074752) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627905540248) (lf 7969885233938512265236) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 7895963155152276619294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543153) (lf 7969633025762309292040) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 8781623046772594769956) (lf 1990887) (lf 1990887)) (lf 3293529)) (node (node (lf 253977) (lf 8264952085320225423400) (lf 253977) (lf 253977)) (node (lf 128107668906181) (lf 9445795890026731372552) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 1153055653616320560) (lf 16980484331) (lf 16980484331)) (lf 864776894858919964))) (node (node (node (lf 13221798021) (lf 123156241842254) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426781003799) (lf 7969822180245194080270) (lf 65426781003799) (lf 65426781003799)) (lf 70927023841377)) (node (node (lf 95667109314694) (lf 7526983236581629083676) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 891795194289455126) (lf 6510321741) (lf 6510321741)) (lf 3473717)) (node (node (lf 1677910037) (lf 95668115193886) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 8707601867903835865096) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 7231952430489609371686) (lf 7852564517) (lf 7852564517)) (lf 3228009)) (node (node (lf 88253503491431971867082756) (lf 139649252048936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249052438445024641036) (lf 7305649320498383061004) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 9076897063737167347768) (lf 16040911023) (lf 16040911023)) (lf 819741998096760862))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 8781623034677966864398) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 10134659219) (lf 7895981168451274506268) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 138552693194836) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353229) (lf 7231871364596804927524) (lf 16980353229) (lf 16980353229)) (lf 3195205)) (node (node (lf 119307280507029) (lf 9371810767442782191646) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217821732469624815622) (lf 1107960283043069960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9076897053841562697766) (lf 7449927751) (lf 7449927751)) (lf 3342711)) (node (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 7305739392490930634764) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 9076843027138708570180) (lf 2007157) (lf 2007157)) (lf 819747502097350696)))) (node (node (node (node (lf 1138823) (lf 12080144436) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 98967723868206) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610181) (lf 9445831921022773657612) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 9445804941206451241048) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1138699) (lf 7822131139562495524888) (lf 1138699) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 109964048269376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691760790363645214744) (lf 828743699055116308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3440927)) (node (node (lf 7822122132367603810436) (lf 1008892084881047580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581231) (lf 7231754255613330292744) (lf 1581231) (lf 1581231)) (node (lf 15101305049) (lf 8560118002699601379364) (lf 15101305049) (lf 15101305049)) (lf 3539279)) (node (node (lf 14765236372) (lf 139648580960286) (lf 14765236372) (lf 14765236372)) (node (lf 119310502125765) (lf 9002902895471056437256) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241449) (lf 1044953867785797680) (lf 15638241449) (lf 15638241449)) (lf 819744752580083736))) (node (node (node (lf 2483200005) (lf 918844280247222339) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 1008901980485697582) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307415701) (lf 8560036925811680657422) (lf 119311307415701) (lf 119311307415701)) (lf 140754468897004)) (node (node (lf 918820095354028164) (lf 9371810764144247308312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 117660629778496) (lf 65424767508503) (lf 65424767508503)) (node (lf 761883) (lf 9076770943156391444500) (lf 761883) (lf 761883)) (lf 3440941)) (node (node (lf 118208171548823) (lf 9371702681051725103134) (lf 118208171548823) (lf 118208171548823)) (node (lf 11806492703664571351088) (lf 9076437670186895654920) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925283) (lf 9076843009546522525732) (lf 1925283) (lf 1925283)) (lf 3440987)) (node (node (lf 237593) (lf 9371765736944066543656) (lf 237593) (lf 237593)) (node (lf 14564270217) (lf 639588116121894924) (lf 14564270217) (lf 14564270217)) (node (lf 16980484269) (lf 8560172056890246201400) (lf 16980484269) (lf 16980484269)) (lf 963856087936163868))) (node (node (node (lf 4764803079) (lf 138546787237955) (lf 4764803079) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 112162266251316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103367511432038939215151126) (lf 8560172033800502018062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249067261)) (node (node (lf 122893) (lf 86871887822876) (lf 122893) (lf 122893)) (node (lf 35737953558553) (lf 9298113888429124780108) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369941) (lf 1153003976569258006) (lf 8389369941) (lf 8389369941)) (lf 3178809)) (node (node (lf 3825410071) (lf 98966650126366) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115943859833552900) (lf 7969741112153366380552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7969876236634862157862) (lf 15638241477) (lf 15638241477)) (lf 3178861)) (node (node (lf 125905692598437) (lf 783720898397323308) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980293) (lf 7305658327697637818380) (lf 13758980293) (lf 13758980293)) (node (lf 2105583) (lf 8707755023276515573828) (lf 2105583) (lf 2105583)) (lf 918821190502998046))) (node (node (node (lf 1122313) (lf 1135030262339436640) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 109963377180726) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 9003056021156922195982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251)) (node (node (lf 46731190542357) (lf 95667980976156) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084382990303170461848) (lf 138552827412566) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8523620447) (lf 8707610890496253411364) (lf 8523620447) (lf 8523620447)) (lf 3162439)) (node (node (lf 101715094446217) (lf 112160789856286) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035937878814244998) (lf 7969822176946659196936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1044936275599491120) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 96218610196615) (lf 9371810775139363586092) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339945998) (lf 7305793435686459179020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664576181) (lf 8560262136579375169606) (lf 139104664576181) (lf 139104664576181)) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 8264961095818015064110) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135043605) (lf 7969669057857863204878) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 9445831971600308535400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13624270987) (lf 9371657641756916432920) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 7231952420594004721684) (lf 119311441764553) (lf 119311441764553)) (lf 3178789)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499295) (lf 8707493781512778776584) (lf 1499295) (lf 1499295)) (node (lf 843877) (lf 8560172045895129923620) (lf 843877) (lf 843877)) (lf 3473749)) (node (node (lf 2080563215) (lf 7895981175048344272936) (lf 2080563215) (lf 2080563215)) (node (lf 15638012103) (lf 8781623031379431981064) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 1108004263508508720) (lf 15906726091) (lf 15906726091)) (lf 10939990040))) (node (node (node (lf 10000343173) (lf 1135017065582231619) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 8265096203806836424750) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134704470204565) (lf 972855590743572494) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 918828892453707908) (lf 10201186328) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577405111) (lf 9298167925027583557696) (lf 16577405111) (lf 16577405111)) (node (lf 1810643) (lf 738672805482364950) (lf 1810643) (lf 1810643)) (lf 3457327)) (node (node (lf 118208171532435) (lf 774706002561171486) (lf 118208171532435) (lf 118208171532435)) (node (lf 565315) (lf 6789077433839769534472) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 828753594659766310) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 532505) (lf 109962437656616) (lf 532505) (lf 532505)) (node (lf 5302231115) (lf 666609713886167052) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 8560181064089500958776) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (node (lf 11611177100) (lf 117659824472116) (lf 11611177100) (lf 11611177100)) (node (lf 122610110881991) (lf 9445615749340171108366) (lf 122610110881991) (lf 122610110881991)) (lf 141304358772929)) (node (node (lf 401423) (lf 6641584557038233780252) (lf 401423) (lf 401423)) (node (lf 35737953443865) (lf 9372081008709192351820) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 8560181045397803286550) (lf 8389369885) (lf 8389369885)) (lf 3391803)) (node (node (lf 3825410069) (lf 100066161770526) (lf 3825410069) (lf 3825410069)) (node (lf 8412670172896167502018) (lf 828737101985349640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 8560262118987189125158) (lf 15906676901) (lf 15906676901)) (lf 3244399)) (node (node (lf 8412526040113757855906) (lf 8264952087519248678956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871693) (lf 972854491231944716) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105577) (lf 9445624786226239815748) (lf 2105577) (lf 2105577)) (lf 1008895937332641822))) (node (node (node (lf 79791760605869319544422404) (lf 16913031292) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362477615) (lf 1135007169977630774) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 9076897040647423164430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 83418980840616371656237060) (lf 100066027552796) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864792845495894168) (lf 9372081019704308629600) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8523604047) (lf 882795691481890852) (lf 8523604047) (lf 8523604047)) (lf 3342663)) (node (node (lf 828746454143238280) (lf 10603839518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964805) (lf 9002839845076273135624) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 972885277557686320) (lf 16040911047) (lf 16040911047)) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 8265060173910305767468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679561) (lf 7969885229540465754124) (lf 1679561) (lf 1679561)) (node (lf 1135041812513980628) (lf 9445705852119044259910) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 864786796906020910))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 8265096202707324796972) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430150867) (lf 8707836057283482812428) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8707908156658962727000) (lf 2023543) (lf 2023543))) (node (node (lf 110512261243017) (lf 5829873772398985314328) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 7231862348601457147924) (lf 53332287348761) (lf 53332287348761)) (lf 3457297)) (node (node (lf 86321931657349) (lf 105563585773596) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575925) (lf 1108015258624950299) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1071946878650023972) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 972878684850651272) (lf 117658348077086) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1107993268392067120) (lf 1908841) (lf 1908841)) (lf 3441023))) (node (node (node (lf 1089541) (lf 1008911880586788928) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 8265006131814288850990) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400518164) (lf 6789140487533087719438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2072701)) (node (node (lf 5167751181) (lf 95667712540696) (lf 5167751181) (lf 5167751181)) (node (lf 134152768102564) (lf 12885540928) (lf 134152768102564) (lf 134152768102564)) (node (lf 123709622395033) (lf 7305793440084505690132) (lf 123709622395033) (lf 123709622395033)) (lf 3326245)) (node (node (lf 84023517438318590189256710) (lf 6420223629252828135454) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019870683611294) (lf 639585917098639368) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1876163) (lf 9076689887159191650340) (lf 1876163) (lf 1876163)) (lf 3178841)) (node (node (lf 253981) (lf 7895990182247599030312) (lf 253981) (lf 253981)) (node (lf 14564270277) (lf 8781713103371979554824) (lf 14564270277) (lf 14564270277)) (node (lf 13429788191944845590604) (lf 1108016358136594480) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 711654507528044572))) (node (node (node (lf 13221601413) (lf 13690830915) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 65426915254343) (lf 1107963581577953294) (lf 65426915254343) (lf 65426915254343)) (lf 14093884496544902529118)) (node (node (lf 43433863667727) (lf 139648178307096) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 8265096218100487585864) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060556353738) (lf 747680004737122326) (lf 122060556353738) (lf 122060556353738)) (lf 3375413)) (node (node (lf 7896026205551489900678) (lf 7084333437505344225310) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1630403) (lf 7305649318299359805448) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1098969576328527910) (lf 7315693637) (lf 7315693637)) (lf 3342691)) (node (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 9076473701182937939980) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8781623057767711047736) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 810737553727979550))) (node (node (node (lf 10134610055) (lf 1135024764781297750) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 7527136373262611120182) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 9445624756539425865742) (lf 118211661586583) (lf 118211661586583)) (lf 1157564759124213952)) (node (node (lf 1225005487863463944) (lf 92369446043676) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101717107974297) (lf 1144052852273938510) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 9076897045045469675542) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 48932092846089) (lf 8265006123018195828766) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630279) (lf 1062924286098276360) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 9445777892120896274470) (lf 7986815079) (lf 7986815079)) (lf 3252619)) (node (node (lf 30239724216359) (lf 9371765739143089799212) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 1107962482066325516) (lf 15906480269) (lf 15906480269)) (node (lf 16443662547) (lf 9076770969544670511172) (lf 16443662547) (lf 16443662547)) (lf 1134993975838007326)))) (node (node (node (node (lf 1204357) (lf 819754099167117364) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 138550008840236) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929188018558074372242) (lf 9003056020057410568204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 8781713147352444665944) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64325255864357) (lf 9372080996614564446262) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972287513) (lf 7231871355800711905300) (lf 48933972287513) (lf 48933972287513)) (lf 3277079)) (node (node (lf 117110136316053) (lf 7896125283639350624284) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 5534653800828964536328) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450695256) (lf 7231952429390097743908) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3359055)) (node (node (lf 121506572181645) (lf 9298167906335885885470) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745161) (lf 7969885227341442498568) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 1062958370958917680) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 702645109250031640))) (node (node (node (lf 4630585349) (lf 1135012670153392192) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 109962840309806) (lf 101716168335497) (lf 101716168335497)) (node (lf 117112149942421) (lf 747675606690611214) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672121417788)) (node (node (lf 112710479093893) (lf 864774696573861912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 1008925627771322520) (lf 8560181044298291658772) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3260711)) (node (node (lf 87421443301523) (lf 8264898036627138740254) (lf 87421443301523) (lf 87421443301523)) (node (lf 70922862534705) (lf 8559928836122088685576) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892547) (lf 9076770951952484466724) (lf 1892547) (lf 1892547)) (lf 3342681)) (node (node (lf 532511) (lf 98967321215016) (lf 532511) (lf 532511)) (node (lf 119310502109321) (lf 9076897037348888281096) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 1153056753127964720) (lf 139104127639725) (lf 139104127639725)) (lf 900805692213452828))) (node (node (node (lf 1105927) (lf 1335374) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 105565196386356) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426780905495) (lf 9002839848374808018958) (lf 65426780905495) (lf 65426780905495)) (lf 70927023841345)) (node (node (lf 95668115988618) (lf 711654508266242076) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772813353) (lf 9298167929425630068808) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 972859988790083606) (lf 8389402717) (lf 8389402717)) (lf 3506485)) (node (node (lf 13745439023113) (lf 9371729702649489375262) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 9002749773083725561864) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 7969822193439333613606) (lf 6778560549) (lf 6778560549)) (lf 3260777)) (node (node (lf 88255274378863047984037892) (lf 6715398563727063498796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124496039062568972) (lf 7969732107153134878732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 9445831945212029468728) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 864780749256523806))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842871013457934) (lf 105565330604086) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804653068439) (lf 9002983963562884136974) (lf 135804653068439) (lf 135804653068439)) (lf 3219847)) (node (node (lf 14161191059) (lf 8264916049926136627228) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 139652204838996) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 7305658340891777351716) (lf 14832738461) (lf 14832738461)) (lf 3260741)) (node (node (lf 101715094462601) (lf 109961766567966) (lf 101715094462601) (lf 101715094462601)) (node (lf 118210990497927) (lf 1152996279987863560) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 882806686598234160) (lf 7449927719) (lf 7449927719)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197523471) (lf 7969822179145682452492) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 9445777908613570691140) (lf 68727329169461) (lf 68727329169461)) (lf 1008898686447255592)))) (node (node (node (node (lf 1204359) (lf 1135006073083625524) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 7527091332868290822190) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 7305577264003856629774) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805189939383) (lf 9076897081329353392216) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1006739467) (lf 7895918115857467949080) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 918839882334961728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 882786895388868628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3473695)) (node (node (lf 7822230218758660702340) (lf 10469621788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581215) (lf 7305541231908302716936) (lf 1581215) (lf 1581215)) (node (lf 17248821469) (lf 9002839860469435924516) (lf 17248821469) (lf 17248821469)) (lf 3375445)) (node (node (lf 14765236364) (lf 9372080983420424912926) (lf 14765236364) (lf 14765236364)) (node (lf 128106595147973) (lf 9445624753240890982408) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 1062968266563715120) (lf 15638012073) (lf 15638012073)) (lf 819738699561877528))) (node (node (node (lf 4630683653) (lf 13423108168) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 11677581358) (lf 128105521160357) (lf 128105521160357)) (node (lf 134704738771093) (lf 9445480641351349747726) (lf 134704738771093) (lf 134704738771093)) (lf 140754468896988)) (node (node (lf 918828891447050372) (lf 109961363914776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 9298122889031309770816) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 8707908119275567382548) (lf 680011) (lf 680011)) (lf 3457325)) (node (node (lf 100615582834823) (lf 6420241643651337650206) (lf 100615582834823) (lf 100615582834823)) (node (lf 17248559289) (lf 9445372551661757775880) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 9445777891021384646692) (lf 1990851) (lf 1990851)) (lf 3473755)) (node (node (lf 532509) (lf 8265006128515753967656) (lf 532509) (lf 532509)) (node (lf 15638012041) (lf 7305550241306580729868) (lf 15638012041) (lf 15638012041)) (node (lf 15906480301) (lf 9002893914660080746552) (lf 15906480301) (lf 15906480301)) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 139646433083459) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 1008905279020580916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038389123694614) (lf 8707745986390446866446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304359002337)) (node (node (lf 3288457229) (lf 9297870667660967264284) (lf 3288457229) (lf 3288457229)) (node (lf 31339772715033) (lf 123158993305676) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 7305793441184017317910) (lf 6241820701) (lf 6241820701)) (lf 3211577)) (node (node (lf 48929945346057) (lf 7084369466302363254814) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111478853765) (lf 8560036922513145774088) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 8560172046994641551398) (lf 15638241445) (lf 15638241445)) (lf 3195245)) (node (node (lf 99517145063557) (lf 7895990184446622285868) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980237) (lf 828739301008605196) (lf 13758980237) (lf 13758980237)) (node (lf 17248919785) (lf 8781541999571487998020) (lf 17248919785) (lf 17248919785)) (lf 89620801503262))) (node (node (node (lf 2751668233) (lf 1144037461594194016) (lf 2751668233) (lf 2751668233)) (node (lf 35737416622125) (lf 112162400469046) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 9445777878926756741134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 864792845495992488) (lf 139652339056726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054863) (lf 9002758795676143108132) (lf 6376054863) (lf 6376054863)) (lf 3211591)) (node (node (lf 119307280490633) (lf 9371864810638310735902) (lf 119307280490633) (lf 119307280490633)) (node (lf 8486466154191170060422) (lf 8560117987306438590472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1098979471933243440) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 127005338427527) (lf 8265042159511796252716) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339913230) (lf 7969876222341210996748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 8707836089169320017990) (lf 139104664461525) (lf 139104664461525)) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1135007172595253302) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 100067235512366) (lf 31338833158153) (lf 31338833158153)) (node (lf 102762974726248130400632900) (lf 9076473702282449567758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050110474928310) (lf 9076870070726705397868) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 111060205011083) (lf 92369177608216) (lf 111060205011083) (lf 111060205011083)) (node (lf 134702591025317) (lf 9298077853035035983936) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 7305739396888977145876) (lf 119311441764505) (lf 119311441764505)) (lf 3195173)) (node (node (lf 47832447000599) (lf 9371954881531346681884) (lf 47832447000599) (lf 47832447000599)) (node (lf 2089143) (lf 9002641686692668473352) (lf 2089143) (lf 2089143)) (node (lf 106994141370981130044981282) (lf 9076680879959936892964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 8264916056523206393896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512009) (lf 9002983960264349253640) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1153040260453302320) (lf 16040943819) (lf 16040943819)) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 1144024264971190339) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 116559910174766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9003002018649834406084) (lf 1044913185855242254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70927023792239)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9371954901322555981888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 6789140491931134230550) (lf 1810635) (lf 1810635)) (lf 3522863)) (node (node (lf 118208171532423) (lf 8264916051025648255006) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 8707538817509052563464) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 882796790993518630) (lf 7315726437) (lf 7315726437)) (lf 3490145)) (node (node (lf 794649) (lf 8265060171711282511912) (lf 794649) (lf 794649)) (node (lf 5167996939) (lf 7305577262904345001996) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 9002902921859335503928) (lf 1957999) (lf 1957999)) (lf 1134992876326379548))) (node (node (node (lf 9597689991) (lf 1135023662652096579) (lf 9597689991) (lf 9597689991)) (node (lf 15839109284) (lf 123157382692916) (lf 15839109284) (lf 15839109284)) (node (lf 122610110881943) (lf 7969885230639977381902) (lf 122610110881943) (lf 122610110881943)) (lf 17249050849)) (node (node (lf 106505) (lf 6715371533333206204444) (lf 106505) (lf 106505)) (node (lf 11511025036863824265240) (lf 14227767374) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305045) (lf 8707836062781040951318) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 48932092846101) (lf 9297978755151535980574) (lf 48932092846101) (lf 48932092846101)) (node (lf 7822338331541218279556) (lf 882780298319101960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8707836071577133973542) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 98967589650476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832738501) (lf 1044912086343614476) (lf 14832738501) (lf 14832738501)) (node (lf 140753462198504) (lf 8560262135479863541828) (lf 140753462198504) (lf 140753462198504)) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 17046986878) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703017) (lf 1144014369366589494) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 9445831922122285285390) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 86321931657363) (lf 7527136358968959959068) (lf 86321931657363) (lf 86321931657363)) (node (lf 864792845361676440) (lf 139654889193596) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6375989279) (lf 891802890870849572) (lf 6375989279) (lf 6375989279)) (lf 3375433)) (node (node (lf 972861642219094152) (lf 1134993975838097438) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259987013) (lf 9076626821371245559816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1044942872669356080) (lf 16040911015) (lf 16040911015)) (lf 3506557)) (node (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843405) (lf 8560181039900245147660) (lf 1843405) (lf 1843405)) (node (lf 1135041812513980596) (lf 8707908146763358076998) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 918829986596020270))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11677491246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309199059) (lf 9002983962463372509196) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260727) (lf 8781695132953935151192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 756688309476966532) (lf 6715317487938654404632) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7717953587) (lf 9371954895824997842998) (lf 7717953587) (lf 7717953587)) (node (lf 48934106505241) (lf 7305649324896429572116) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 99516339658901) (lf 9371810766343270563868) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575917) (lf 1108015258960576620) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1098968476816900132) (lf 17114587351) (lf 17114587351)) (lf 3440973)) (node (node (lf 237595) (lf 9298122870339612098590) (lf 237595) (lf 237595)) (node (lf 57730333745221) (lf 8707745983091911983112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 1153029265336860720) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473791))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 105564793733166) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311307530437) (lf 7305649321597894688782) (lf 119311307530437) (lf 119311307530437)) (lf 70926889558125)) (node (node (lf 95118293049483) (lf 98966247473176) (lf 95118293049483) (lf 95118293049483)) (node (lf 134152768102548) (lf 1135012667535769664) (lf 134152768102548) (lf 134152768102548)) (node (lf 1008925627905638552) (lf 8560172037099036901396) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162407)) (node (node (lf 84023517546408279848181778) (lf 6715371534432717832222) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1581121) (lf 7231763262812585050120) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8560262117887677497380) (lf 1876131) (lf 1876131)) (lf 3211609)) (node (node (lf 4362330141) (lf 8264925063722461151272) (lf 4362330141) (lf 4362330141)) (node (lf 15638012101) (lf 9003074032256896827400) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 1153052355081388080) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 774704902311346204))) (node (node (node (lf 11074183301) (lf 1135019264605519939) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 1152999578522746894) (lf 48934106488855) (lf 48934106488855)) (lf 1153061708850118878)) (node (node (lf 783713206178758790) (lf 6198817663272125448220) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986675685179542) (lf 116561655005256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 9076545764274534137878) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 7896026205551422750854) (lf 7895990176750040891422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1663171) (lf 7969732104954111623176) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1107976775717486630) (lf 7315693605) (lf 7315693605)) (lf 3178857)) (node (node (lf 1368227) (lf 9371954888128416448552) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 738667307924226060) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 9003056044246666379320) (lf 17114718443) (lf 17114718443)) (lf 810734798842003486))) (node (node (node (lf 11208351879) (lf 1135024762163740739) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 864791189248278582) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164759) (lf 8560262105793049591822) (lf 135804116164759) (lf 135804116164759)) (lf 3162371)) (node (node (lf 1204243) (lf 6420241642551826022428) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 117661971955796) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 747687701318516772) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 84122774184073) (lf 105563719991326) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834058006599) (lf 1071931485487235080) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 9076861025044543668262) (lf 7047274567) (lf 7047274567)) (lf 3277175)) (node (node (lf 88858040197222780681601030) (lf 7527136367765052981292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306960629957) (lf 1152998479011119116) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 9445705851019532632132) (lf 16577880275) (lf 16577880275)) (lf 1144001175226966046)))) (node (node (node (node (lf 1335429) (lf 1008905283517022260) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 139649520484396) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 9076861010750892507148) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 9076861052532334362712) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 900812294652502150) (lf 9371648634557661675544) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325255864341) (lf 7896107289032050409536) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 7969741118750436147220) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 99516339626117) (lf 8265060165114212745244) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107757) (lf 630578717843881992) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 7305739405685070168100) (lf 15101321433) (lf 15101321433)) (lf 3408207)) (node (node (lf 10537304204) (lf 9371954882630858309662) (lf 10537304204) (lf 10537304204)) (node (lf 12101460469257547055112) (lf 8560181037701221892104) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257865) (lf 1107994367903711280) (lf 15638257865) (lf 15638257865)) (lf 756694357796782104))) (node (node (node (lf 2483134469) (lf 1144019869408149568) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 112161863598126) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510599237781) (lf 7305658328797149446158) (lf 121510599237781) (lf 121510599237781)) (lf 114852565098911132447113276)) (node (node (lf 112711552966797) (lf 8265006119719660945432) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 9298113881832055013440) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 8707754996888236507156) (lf 761939) (lf 761939)) (lf 3326247)) (node (node (lf 118207768879251) (lf 92369580261406) (lf 118207768879251) (lf 118207768879251)) (node (lf 8657575993) (lf 8707502788712033533960) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 9445705833427346587684) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 794655) (lf 8264961092519480180776) (lf 794655) (lf 794655)) (node (lf 128106595131529) (lf 9445831918823750402056) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 7305793459875714990136) (lf 16980484325) (lf 16980484325)) (lf 918820090991370268))) (node (node (node (lf 1543577607) (lf 639043) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 8265042163909842763828) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215151174) (lf 7305793436785970806798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 70927023611969)) (node (node (lf 95668115988614) (lf 7822131141761518780444) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772813337) (lf 138551887888456) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 1098960780235505686) (lf 6510321693) (lf 6510321693)) (lf 3359031)) (node (node (lf 48929945346069) (lf 7896017198347805163550) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 747672308155727880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733)) (lf 3309929)) (node (node (lf 88255274414891845003001860) (lf 7084333445201925619756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153036) (lf 8560027917512914272268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958125) (lf 7969885260326791331908) (lf 1958125) (lf 1958125)) (lf 864777994370547742))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 9298023804341949300790) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 9076770939857856561166) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 115458788458643) (lf 94568469331996) (lf 115458788458643) (lf 115458788458643)) (node (lf 101716973658265) (lf 9372081013107238862932) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980353181) (lf 7969741127546529169444) (lf 16980353181) (lf 16980353181)) (lf 3293509)) (node (node (lf 119307280507017) (lf 7896125284738862252062) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575462789314) (lf 7231952413996934955016) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 891813885987192880) (lf 7986798663) (lf 7986798663)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322920488879339946054) (lf 8560117989505461846028) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724904574675183108148) (lf 9076861041537218084932) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1008906383028650038) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 819750794927980590) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327403610133) (lf 675618012652552206) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050111280365750) (lf 9445831962804215513176) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9597722763) (lf 86871619387416) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 7822338327135587500096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210304249880) (lf 1098959680723877908) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3490079)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2089153) (lf 7969624018563054534664) (lf 2089153) (lf 2089153)) (node (lf 17248821465) (lf 7305793448880598712356) (lf 17248821465) (lf 17248821465)) (lf 3391829)) (node (node (lf 120956816359564) (lf 6420241649148895789096) (lf 120956816359564) (lf 120956816359564)) (node (lf 110514274869385) (lf 8560262102494514708488) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1071975465952673840) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 954846689523949592))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 1135002771931119662) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206597) (lf 882783596853985294) (lf 134705007206597) (lf 134705007206597)) (lf 140754468831452)) (node (node (lf 918828892453707914) (lf 112160387203096) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11437512781245968695334) (lf 9371909865326282195008) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825608356753915930) (lf 9076843000750429503508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506477)) (node (node (lf 118207768879239) (lf 6715389548831227346974) (lf 118207768879239) (lf 118207768879239)) (node (lf 17181450424) (lf 8707529810309797806088) (lf 17181450424) (lf 17181450424)) (node (lf 1990819) (lf 9076861023945032040484) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 794653) (lf 105564391079976) (lf 794653) (lf 794653)) (node (lf 128107668906121) (lf 7969633027961332547596) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 9445615772429915291704) (lf 139104127590573) (lf 139104127590573)) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 14228414548) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 12080234548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311441748167) (lf 9002893891570336563214) (lf 119311441748167) (lf 119311441748167)) (lf 17249067233)) (node (node (lf 122889) (lf 9371657643955939688476) (lf 122889) (lf 122889)) (node (lf 35737953542185) (lf 138552156323916) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 8707745990788493377558) (lf 8389369933) (lf 8389369933)) (lf 3277113)) (node (node (lf 48932092846103) (lf 7527091324072197799966) (lf 48932092846103) (lf 48932092846103)) (node (lf 125908377247941) (lf 8707610875103090622472) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7969885243834116915238) (lf 16443613413) (lf 16443613413)) (lf 3244397)) (node (node (lf 99517413499013) (lf 8264925065921484406828) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 882782497342357516) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941737) (lf 9002902928456405270596) (lf 1941737) (lf 1941737)) (lf 86866653634590))) (node (node (node (lf 4899151881) (lf 16912769148) (lf 4899151881) (lf 4899151881)) (node (lf 3288719405) (lf 9298077847537477845046) (lf 3288719405) (lf 3288719405)) (node (lf 9076770979996205891734) (lf 9076861011850404134926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 83418980840616371656237074) (lf 98966515908636) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864792845495992472) (lf 138553498501216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523604055) (lf 9445480653445977653284) (lf 8523604055) (lf 8523604055)) (lf 3260743)) (node (node (lf 119309428007061) (lf 963857187447881758) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035945575395639430) (lf 8707691939896383438856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1153022668266995760) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 6715398561535624495238) (lf 918828887218683948) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644899552838074382) (lf 8560172032700990390284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461493) (lf 8781623065464292442182) (lf 139104664461493) (lf 139104664461493)) (lf 810743601377476654)))) (node (node (node (node (lf 1597579) (lf 1144014369366499382) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 7527136368864564609070) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762089264516544363790356) (lf 9445408583757311688718) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372058511608756486326) (lf 9076897092324469669996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1155085) (lf 7084324427007554584600) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 9371864829330008408128) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 7969822183543728963604) (lf 123709622509721) (lf 123709622509721)) (lf 3227941)) (node (node (lf 47832446984211) (lf 138548935098396) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433759) (lf 9076428662987640897544) (lf 1433759) (lf 1433759)) (node (lf 1892581) (lf 7969885242734605287460) (lf 1892581) (lf 1892581)) (lf 3359063)) (node (node (lf 10671546511) (lf 94569274638376) (lf 10671546511) (lf 10671546511)) (node (lf 128107668906183) (lf 9076770936559321677832) (lf 128107668906183) (lf 128107668906183)) (node (lf 130857723322570) (lf 1099005860212703280) (lf 130857723322570) (lf 130857723322570)) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 112155421147203) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 117659421818926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117540287063797563540) (lf 1062927584633159694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457138711704186634747998)) (node (node (lf 3154370575) (lf 117657945423896) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 7305649325995941199894) (lf 1827027) (lf 1827027)) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 94568603549726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 614467) (lf 6125057697579801018376) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 891803990382477350) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 794689) (lf 1008898681950814248) (lf 794689) (lf 794689)) (node (lf 15772262603) (lf 8707529812508821061644) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291535) (lf 9445624779629170049080) (lf 69826438291535) (lf 69826438291535)) (lf 1144000075715338268))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (node (lf 129753983254668) (lf 138550545711156) (lf 129753983254668) (lf 129753983254668)) (node (lf 135804250415303) (lf 8560181040999756775438) (lf 135804250415303) (lf 135804250415303)) (lf 17249050817)) (node (node (lf 3288440841) (lf 7084306414808068325404) (lf 3288440841) (lf 3288440841)) (node (lf 11511056563710617518104) (lf 15033172046) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101305037) (lf 9076770944255903072278) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 3825410057) (lf 7527136360068471586846) (lf 3825410057) (lf 3825410057)) (node (lf 8412634141899923931268) (lf 891787497708060680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8781623047872106397734) (lf 16443547813) (lf 16443547813)) (lf 3342703)) (node (node (lf 8412526037914533249156) (lf 7084369473998944649260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480325) (lf 1062926485121531916) (lf 15906480325) (lf 15906480325)) (node (lf 1990771) (lf 8707836088069808390212) (lf 1990771) (lf 1990771)) (lf 10603749406))) (node (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348821) (lf 9445840929321540042766) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 99516071190675) (lf 864776895597117468) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 882783600545136654) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 972867685371478052) (lf 8523603999) (lf 8523603999)) (lf 3408201)) (node (node (lf 972878684850667668) (lf 1144001175227056158) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 40136939708425) (lf 9445561702846107680776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1062957271447273520) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 1008900880974069804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843401) (lf 8707754992490189996044) (lf 1843401) (lf 1843401)) (node (lf 1135041812513849524) (lf 9445777909713082318918) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 95668451000366))))) (node (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 9076770938758344933388) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 9076843038133824847960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 900803497552822404) (lf 702645109988229144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 7969732111551181389844) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389140541) (lf 1108019656671526939) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 1107975676205858852) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 253979) (lf 9371909846634584522782) (lf 253979) (lf 253979)) (node (lf 48933166948361) (lf 9002893888271801679880) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760168) (lf 972886377069330480) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 9298023799943902789678) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530389) (lf 7969732108252646506510) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792889672658419772)) (node (node (lf 112710479093899) (lf 100065759117336) (lf 112710479093899) (lf 112710479093899)) (node (lf 134152566636692) (lf 1144019866924728384) (lf 134152566636692) (lf 134152566636692)) (node (lf 977398781112287384) (lf 9076680871163843870740) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 7084306415907579953182) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575921) (lf 7305550239107557474312) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 8707836070477622345764) (lf 1925351) (lf 1925351)) (lf 3277145)) (node (node (lf 6509813789) (lf 95668786282536) (lf 6509813789) (lf 6509813789)) (node (lf 13490495625) (lf 9076861008551869251592) (lf 13490495625) (lf 13490495625)) (node (lf 13429720636300764741676) (lf 1108019656671526960) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 864780749122306076))) (node (node (node (lf 13221666949) (lf 117653516173379) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426915254295) (lf 7305739393590442262542) (lf 65426915254295) (lf 65426915254295)) (lf 2105473)) (node (node (lf 86871016292486) (lf 7084261378811794538524) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 117661166649416) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 882787994900496406) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 1253401) (lf 8264925058224903012382) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1153012772662280230) (lf 7852564549) (lf 7852564549)) (lf 3211625)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124504285601153092) (lf 7231862344203410636812) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718439) (lf 9076861034940148318264) (lf 17114718439) (lf 17114718439)) (lf 819744752982736926))) (node (node (node (lf 13355835527) (lf 1144031961552699459) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 7822284278442500816950) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804653068487) (lf 8707836058382994440206) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 1543675923) (lf 7084324429206577840156) (lf 1543675923) (lf 1543675923)) (node (lf 101717107875993) (lf 123159530176596) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832803997) (lf 6789149506826970382372) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 101715094462613) (lf 9298023791147809767454) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217785703672605851654) (lf 1098953083654111240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 9445804913718660546598) (lf 7047274535) (lf 7047274535)) (lf 3309943)) (node (node (lf 88859811120685952419553314) (lf 864785691690139692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 121509793800333) (lf 7231952416195958210572) (lf 121509793800333) (lf 121509793800333)) (node (lf 135256306770130) (lf 8707908145663846449220) (lf 135256306770130) (lf 135256306770130)) (lf 774711505823563816)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 8264952088618760306734) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734814781461) (lf 9076897039547911536652) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310323415) (lf 9445795934007196483672) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 900812294652502148) (lf 711652309242986520) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 8265042170506912530496) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565912) (lf 8560036929110215540756) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3408159)) (node (node (lf 117110136348821) (lf 112160655638556) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581239) (lf 6789032397843495747592) (lf 1581239) (lf 1581239)) (node (lf 17248821471) (lf 7969822192339821985828) (lf 17248821471) (lf 17248821471)) (lf 3457359)) (node (node (lf 120956816359564) (lf 138549069316126) (lf 120956816359564) (lf 120956816359564)) (node (lf 13490512069) (lf 8707754990291166740488) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 1153030364848504880) (lf 15638257833) (lf 15638257833)) (lf 783715955561054232))) (node (node (node (lf 4630618117) (lf 1144019866924638272) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 963865983540903982) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704738771141) (lf 7969741115451901263886) (lf 134704738771141) (lf 134704738771141)) (lf 1153060609204256988)) (node (node (lf 774704907278172292) (lf 105563317338136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 9371900858127027437632) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 8707836061681529323540) (lf 761931) (lf 761931)) (lf 3375405)) (node (node (lf 87421443301511) (lf 9297915704756752678942) (lf 87421443301511) (lf 87421443301511)) (node (lf 8657575985) (lf 9002650693891923230728) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 8707908128071660404772) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 6510092319) (lf 100066832859176) (lf 6510092319) (lf 6510092319)) (node (lf 15638143177) (lf 5534662810227242549260) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 7969876246530466807864) (lf 16980484301) (lf 16980484301)) (lf 954848888547205148))) (node (node (node (lf 2617319431) (lf 138549404860494) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 103366625961301253300994070) (lf 7969876223440722624526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 70926889394241)) (node (node (lf 1006739465) (lf 8264852999531353325596) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558569) (lf 7896161338824648720460) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 1107967979624464406) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 1677910025) (lf 8264952079822667284510) (lf 1677910025) (lf 1677910025)) (node (lf 97926681115941660810297348) (lf 6789149491433807593480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 7305793449980110340134) (lf 16443580645) (lf 16443580645)) (lf 3342697)) (node (node (lf 99517413531813) (lf 7527055302971760164908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124504285601103884) (lf 747674507178983436) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958121) (lf 8560181070686570725444) (lf 1958121) (lf 1958121)) (lf 900806791725080606))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853629116558) (lf 8265042165009354391606) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798002144061571270) (lf 8707908115977032499214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 1220629) (lf 7084333436405832597532) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 123159664394326) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338135) (lf 8560036937906308562980) (lf 6510338135) (lf 6510338135)) (lf 3342661)) (node (node (lf 119309428007063) (lf 8265060166213724373022) (lf 119309428007063) (lf 119309428007063)) (node (lf 963880284776317062) (lf 7305739390291907379208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 972878680487821360) (lf 7986798631) (lf 7986798631)) (lf 3219847)) (node (node (lf 100617059377319) (lf 9298023798844391161900) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423038629232654) (lf 9076626823570268815372) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664576213) (lf 9445831951809099235396) (lf 139104664576213) (lf 139104664576213)) (lf 819749701120606252)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 7822239238048180518958) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 7305586271203111387150) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050111280234678) (lf 9076861061328427384936) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 13624254603) (lf 9297870665461944008728) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 8265060184905422045248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509781) (lf 1153002877057630228) (lf 123709622509781) (lf 123709622509781)) (lf 3522847)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 1499311) (lf 8559919828922833928200) (lf 1499311) (lf 1499311)) (node (lf 1153045214564942040) (lf 7969876235535350530084) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597)) (node (node (lf 1302559) (lf 7084324435803647606824) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 8707836055084459556872) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 1098997064119550000) (lf 7449976939) (lf 7449976939)) (lf 1008895936929988632))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 1144009971320078382) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330671253) (lf 891790796242944014) (lf 121510330671253) (lf 121510330671253)) (lf 139104597410012)) (node (node (lf 7527046286980775231620) (lf 1008889885857792024) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512781245968695318) (lf 123158187999296) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827037) (lf 9076861015148939018260) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 118209782161559) (lf 7084324430306089467934) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 675614714117668872) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9445831934216913190948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457)) (node (node (lf 6510092317) (lf 8265042157312772997160) (lf 6510092317) (lf 6510092317)) (node (lf 8560262138234951729288) (lf 8707502790911056789516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127393965) (lf 7969885253729721565240) (lf 139104127393965) (lf 139104127393965)) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748119) (lf 9076680867865308987406) (lf 119311441748119) (lf 119311441748119)) (lf 17249067201)) (node (node (lf 3288457225) (lf 6420223628153316507676) (lf 3288457225) (lf 3288457225)) (node (lf 35737953542169) (lf 139651667968076) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 7969885235038023893014) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 1677893641) (lf 8264961087021922041886) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289221) (lf 9002758780282980319240) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8560181054193896308774) (lf 15906676933) (lf 15906676933)) (lf 3162479)) (node (node (lf 6641602578041397330052) (lf 9371729710346070769708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 891789696731316236) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 9076689904751377694788) (lf 2105581) (lf 2105581)) (lf 963857187447791646))) (node (node (node (lf 4899282953) (lf 16912449603) (lf 4899282953) (lf 4899282953)) (node (lf 3288719401) (lf 12214452278) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061472918) (lf 9445804900524521013262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)) (node (node (lf 83418980840614172431630340) (lf 7822239228152575868956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 833265998702641304) (lf 139653010145376) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 828752495148138532) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 119309428007049) (lf 1008893184392675358) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 8781478916191355863048) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 891820483057057840) (lf 15638257831) (lf 15638257831)) (lf 3441021)) (node (node (lf 8486322024707362447522) (lf 7896125292435443646508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101173961) (lf 9076680866765797359628) (lf 15101173961) (lf 15101173961)) (node (lf 139104664330421) (lf 9002983994349209714758) (lf 139104664330421) (lf 139104664330421)) (lf 819750800632234030)))) (node (node (node (node (lf 1335443) (lf 918839882200670272) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 864786791201767470) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632852) (lf 6125057700878335901710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1024123)) (node (node (lf 3020136461) (lf 94568200896536) (lf 3020136461) (lf 3020136461)) (node (lf 134702322458773) (lf 954868679756595264) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 8560117993903508357140) (lf 119311441666201) (lf 119311441666201)) (lf 3260709)) (node (node (lf 47832447049751) (lf 139648446742556) (lf 47832447049751) (lf 47832447049751)) (node (lf 2089135) (lf 6051171642093026263048) (lf 2089135) (lf 2089135)) (node (lf 1925349) (lf 8560181053094384680996) (lf 1925349) (lf 1925349)) (lf 3408215)) (node (node (lf 122056462221454) (lf 7084333443002902364200) (lf 122056462221454) (lf 122056462221454)) (node (lf 119310502125705) (lf 9445705818034183798792) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1153049056546455600) (lf 1941613) (lf 1941613)) (lf 1134990677303123992))) (node (node (node (lf 10000375941) (lf 963882476215304259) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 123156980039726) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9003002018649834406036) (lf 1071934784022118414) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093889002893577470046)) (node (node (lf 5301854223) (lf 123155503644696) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669463) (lf 139650862661696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 7969732112650693017622) (lf 1827019) (lf 1827019)) (lf 3211569)) (node (node (lf 7896026205551489900690) (lf 9371720695450234617886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 680003) (lf 738665108900970504) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 972868784883105830) (lf 7047258181) (lf 7047258181)) (lf 3162467)) (node (node (lf 303139) (lf 116559507521576) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 675616913140924428) (lf 13758980235) (lf 13758980235)) (node (lf 69826438094895) (lf 8560262128882793775160) (lf 69826438094895) (lf 69826438094895)) (lf 756694358199435294))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (node (lf 15839109260) (lf 139650057355316) (lf 15839109260) (lf 15839109260)) (node (lf 119311441649815) (lf 9002902898769591320590) (lf 119311441649815) (lf 119311441649815)) (lf 141304224555201)) (node (node (lf 401421) (lf 7822176177757792567324) (lf 401421) (lf 401421)) (node (lf 11511056563710483300376) (lf 16912449614) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 16980386013) (lf 9003056025554968707094) (lf 16980386013) (lf 16980386013)) (lf 3375425)) (node (node (lf 5972893705) (lf 864777995108745246) (lf 5972893705) (lf 5972893705)) (node (lf 8412670170696942895236) (lf 972852292208689160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9445705834526858215462) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 8264961094718503436332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931085) (lf 1071933684510490636) (lf 13758931085) (lf 13758931085)) (node (lf 7986913395) (lf 8781623064364780814404) (lf 7986913395) (lf 7986913395)) (lf 13087522846))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477609) (lf 9298113876334496874550) (lf 4362477609) (lf 4362477609)) (node (lf 48934106603593) (lf 8707538824106122330132) (lf 48934106603593) (lf 48934106603593)) (lf 3326217)) (node (node (lf 99516339626131) (lf 7822284264148849655836) (lf 99516339626131) (lf 99516339626131)) (node (lf 352283) (lf 1152999578523361294) (lf 352283) (lf 352283)) (node (lf 15101321431) (lf 1044925280483147812) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 7969822186296669536392) (lf 8265096195010743402526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333745223) (lf 7305793433487435923464) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 1071964470836232240) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 1384489) (lf 11543363628) (lf 1384489) (lf 1384489)) (node (lf 15034056904) (lf 9076689873965052117004) (lf 15034056904) (lf 15034056904)) (node (lf 1103514964915290292) (lf 9076861042636729712710) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 963865983540813870))))))
set_option maxRecDepth 524288 in
private def p22370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0e0e282c31ca507be0f78e9c824f1a3409342bd838a0af42bf81f69ddf071477741438afa050a38ac7750e293b5619c853f1da93c4619d8f109cb715fc15e8e5a9c9b01b4726443781d6130a215c43708553c5619c834e9e2707040f54efd8382159c77e4f0d838a3c32788c44506d13b760e08edc9e1f10c40ba84a69c7b071415e8e3c8e431c843b587309e1b0aec71e4f0b8a7a3ada777c57f1ddd0536073814d024d118623384608e871ab428d86dd0e850e76035839c884f109c2614f098aea0dc61a1806106e11d8e24388ba8ea71dbc3a947598ec61d622d3c24d0a860f142d3475d82e600e404545c38b861ab436e875c9dcb15442188ee48daf1dfc36b83009e0f0ab47734ec782e600e404341219d8e0482782c3430aea0e841b84f03838a38f23b4c6090ed21ab2395c03901091a3634686dd0e550d7e1a0835e9e03139c0c746bd8d7a1a92778c3ad1de11a263b686889dff0afc0a04efd855a07aa1f3c34100860f9a77dc6e908261dbc39284948b4f165c2d34ef981ce049a763c1971d150e762ba8343073a3b1a77bc26101910f9e1f4835c87af0f9c1eb84c288c311842614ef580a23b8a3b4c6dd0ed107ee0e281fa9de715d41c98ef18aa21652777c2bd03f53b961a08ee488d311a42614eed805639ea775c1c10ade0acc0f54ee98a9e17fa772c0471dc93b9e0e0857103d539be2bb8e6e9dcb0ea41af4ee3867615b422183689d9305dc046474f8e9e1ab205cc2ad051a02e47644ee1800e005c2ad842f06bd116e219829d0225115e22d845709853b7e2c588ad0e893b7613281e89cf70ce42a38411069d11de1a183951cf511d623a84bd08ed3b6e0368e2e9db3126c76bc40308e53b56209834e9cfb156c2178e7c8e7f0d0439f474f8dba1d3c2c3412386760da4091868b0de93b4e3a680790cfb1cd433e4ed182da01740454ecf8afa01841b94ecd806e186a765c54f0b2917ce0df85f29d9307047624ec788be0dca762c56700aa07aa1b6c34306d93b0e355868b8eb61a2a760c237076a023275fc06706e138f60368e3c9d7b04c428384729d77041c273843e828711741b6413f8286004c09f4601838601040eb45fd8c0214842fe4eb98c3e135405183cf0b42094c3bc86b38ebe1aca75bc5650b153ad6121826a9d67157c0ef4eb185860afc11d442b8856130a757c095015d3ab62f085fa9d5717842ad85fa83fb0c6418e81fc9d531c0c3ba870c9c5b09ac3108e2c9ccf399c16f41cb837e00b412781ca9d3b02540644e9b812a031230dc0950165185e30b85290c3504060808e9a9d2b3a740dd8e949d4f3a9c44581a311293a9e0d481b111a13a960de81bb115d3a867508ea3837606e455b4ea1915e06f445f47838f121b6e18086e50db51b3e3c1876b0d9d3a7e0dd81b511153a7674a81a913113a6e27381909d330afc2384e979d2a06a40dc89649d2b22540d688be9d2706c40dc890291132224748c1bd036a240a747c883123206c445f4e8d812a02c2202c4050bcd3a2e04a80c69d13005429b4e8786760d9a742c69f0ec31d6c3b04e8384620962360c7630d813a062c481e91cff03343a246bd8eda1af238bc76b0e2d39f61a083ab1cf700f41af4e7986720d32456c76d0de11a460df81ca8c4f187c313462b80ba021a2f1c5e3098517ce14485410062073216dc53f070a162a05cc2db0d4a1db436840b5816a002405c44af8be617bc29b43cf861a168431543cb879612bc1e746718ce21a42441c1bb036a06b444148899cf222240d988ac9cf306c40dc89009cef13a431a429b8c6618d42f085550a6d023e0e1803b0aba0a6c11881dc811b023c003808c8cd7011c1ad4669800a19ac334459b8b360f0273ac09707a602ca1bac06b06e939ce3be873686eb0d0c236857d06e939c62a883589cdf071415d822d03f510d62a081ca885310a421a84c29cdb1784735c2bf0c311b4e34d86d29cd31db43a24e259c4a243c05188ec9ccf1d2c36ac75b0da90dbe1a1836e9ccb0d040e180490041398e20184c29cc30e4c35146858ede1a1272fc7450eaf1db43ab4e5d8abe01241ae469b8ede1a6a72dc5e10c310dbe22f839706dd39661cc86a38aea3952337c66f0d451c9e3ad87269caf0d0c1b74e5586860dc2717c3431ca91a4e1f786730d251c3e717870e9cab16041b84e538afe07ea728c1c503f9393e27081929c43139c7104e4d868616041ba4e4b838a16040fe46578ca2195c55c470b8efe1c2a343c75b0d0d1d563b187549c9317842fc4e478ede1ba271ec58103f51c763bf871c8ddb38f438e46738ce61c3a338c6710e411a8637687350d41124624886e90ede1c92056c4eb0159391609881809c8713b40c94e418dd21dbc3a34e3f8d8e1dac3bb4e3d8efe1b0a71dc51d0c2938e602d80890012031a719ce33066138de0e782588d8b1dd43624e35868a0d1c2614e338ee61b82718c10503210ade14182b68e7f156c1af46e38d3203363b686a48197032c00880cc8ceb1e2419886750dc51aee33a86ba8ccf199c39f851a9c5b38b43204e2f8ebe1e12099c07b02660602716c7850d731d7c35c46b78efe1ada715c0e9004138a6201843e8ee71dd43b94e278f0e1a5639e86948efb1dfc3be40ad815a064a712c09f014227ea711c52f0a3e13b40c88e210c6e04142ff4e21820e064270fc0830305) (ReplayFast.packedGroup 6 0x7fc0448f430742371c1108e1683df0e6c02e81ef08a31a8c70b41ef80ba021c0b58165196e02240f78d650b06159c11d83671bda157c72e835f09c60f44563842d88c611a20f7c05d0b020e6c72a41e5851217cc091c6d305bd04867348dfe811f023c7a88c74811f3d54606803719c238346d0805b024202240428377028e07946b28055073637fc222857106d21bcc37c86f71c8e1ab43a687311b8e05c465b80e70246065c74d826103d208047928d351c2e023c1d68e1d1cf637b20f2c05b1eaa303401b812101123d4c02d81210e7a386c7aa8c0d006e02241bb8ce11c1a015c222856906d21bdc3a681e51e9a385a0f2c05b1e4a1dac7a28dec82433d546068ce11c1a07fc0908d3503ca0ddc0f78d65045e385c2a0839b1bfe015c22285651e420da20f7c3771ea601540ff809500b611142b883690df21ab42bd41e59c1a33847aa8c0d024234d402d80371b42021c0a381e51b8e08ac11b82ef02e2359470b8cb700aa159c2a080e703de37fc23a837f088a2a340d5812283df07bc2288f3c83df3cdc6f687350a3a3afa0f2c05b006e021c67081211a6a07fc04a842d0da21b54066874b0e4207bc70b822f1aca015477b81e483df0b1c69a81ff00b6160c2a0823b03de09b42c48e1a8e43016c15582ad1aca3b541368e171c3615042c4c5610b0d10b60ff842d055616241568e17045e35922c4c2c7028e34d40ff805b006e36842c18541047609b470d85610b0e1d1c34d85f3196e0ca416f828b1c3a1cfc6f68f370b1110b62168da0824307fc04a805b0462089c11a8dc71aca385c0aa80550ace1c8415686ab019a1a2c3a282db1bda39940728120885b0ca421646a18a961a443508f149e6f0e141bc8f371c2d3c966d082210432371c69a808f1e4a38727aac0df1b413d4e1cd8dfe9ea303646d04f4f9c2e35947a6c57703f63d2e18b81f89e93157c0ee4f47846e371a7a2c03d074e0222796c53f1e593d0e02e816b01093d0601d81d69e7f1cd460640b981721c8402e8ce09e7b39fc70d4f3b9e1237fa79cc69b03993c160308f049e6f39646ff40b9807a021c0a38e7d1d8e05b405c4f358d0e1a7a799c03d075a022205ccce1196e02e470e476f820a3caa2c4c0350a8216243a38e470d3639e434883c3048a3b3208ec367196d024601a8f15039a10343b740058ae201640e0833b019a22b47988ee706d2024408e80049e6315c402c8f07819a15ee77b81e884db09b42bd8e508e7b09b439e4cbf997e1114783442d82aa0b72213c42d084d3c4602b8f109e5f111c304443988720d82691cd2319793cb63728e410b091cc610487309e5713ac0c84f298e4e1bd277ecee308863bf2793c4df0c5d3c9629e85849e4701543904efb9df61b9276fc4db08793a1e2b28e870a7e3b7a790c8ad0e8a3ada78fc43106bd3c7667e84471a0d3c6e13181e89e3300f478bc55106b93c2e2b985949cf700cc73d4f07889634aa65fccbf0886330277ec6f50e4e124a76ac22f00be02223a0c7411a22339c1068cf69d9f13ac0c74d23888a111c6914eb9831e13ac1ad4cbb8a06067a39fc4390e7d2b1e0308e568eff2b1c08f8a708eeb066465d476d80a6098c2b381e88ed714fc2c447658aae0d723afc66106691d6e270818e8e831d0467f820919dd1d06108822119c91cf62bd81f886e716041b9412380ae048a228c56708a11cee1868eb88e6b0d0476a445b82ea116a399c37f1e151cc602c8f06886b06fc21a43cf8c3e0f3a32bc6550cad18b630f862c839306fc0e441cd837e07321a8c33906a10ade16482b68337061c0cd41ed838207b20f2c1c103c90da619d836883d307040f441e78382079a321c6210c8518fe310863e8c7b188431e46298c3e18a2320c6210c811b961c28ece8d2f1b9434b471b8e7a1cea384c73d0e351b7639e87088cff1b7433f466d8e6a19b2394c7350e511bde39a86f68e0f1d7c38346ff8ebe1bfa341c75f0d051b1e3b586c68ccb1dd433243018eea0c02381c7750e051b663bf86d88d9b1dfc366472f8eb61d92002c76d0009146e3a0851a896b1cc425a472d8e6612d236cc72d0969199639784b486031b6418040058cca0012336c66d000915e62bc836c9d8305dc7604ee780b23b9a77ac3811de93afe1a18ebe83fb07140fe4eb383863aca0e5c5450395166e1a2859a8be708742f9466b868219aa1b7c06b06dd39c61a08e7083f307140fc41f7838a07da1e0c3450781077e0e181de83bb070c0ee41d9838607620edc1c303b507d60e281f486b70d041ad436186820d821b9c34306e5102e1a3840a83af070c0eb435d86820d721acc34106b10b0e03482c29cdf01a47374e4b80da392a72ec3411cb93b561ef835c9d8b100c237412b825600821b3c38506cd07ae2b381c11ca607aa761c3951ca9053602a81c1029a3b0c7624ecf80663b52228c20d08a13a060308e7f8af23952734c0611c5d399e1cf834308ba3b3a352c5650d4a39a475b43e78aae0f9a3b7c28702251ab636e86ac8e43084477e46f1897211ba352c1c106761a9437881eb06d21ba61558441028111460e082651d01105e01e83ab1da1103e04c80c886cf00cc16d8e411da902e610880b8869f399c2c3434d80660cec3a387450ede1db437486f1069a0d3c1b48367082e103c27983b9096a1c842284e539cfe162a346c0090191)) (q (ReplayFast.packedGroup 6 0x15942b88e171aca0ed411b808b80be022a011c08f0066371c0118ec11c2d008e0028037011e00cc6e381771b42008c008805f00b6359463a876d0d4e1a6c1d8808d046234d4090837b1bda0f7c1ad80b30862091465b8031086904866d081230046017c6b2805b18ea394c3b64023800a00dc04780331b8e05dc29c8086800b00cc6e3808f1b4230340118ce1024207fc1188237045634d470b8d65049200b42b38055086a1a640668f1b18ea016c0f48377073e00146ff41e9824207fc0198dc7045635946d0802319c2015411b8e170ace08c469a8c0d005a092421a8699019a3c6c63a805b03d2098404781770d1a021a090c08f0066371c0bb83b10119008e04783b1181a023c01180b980663b246e340238066371c6d081ff046208dc1158d351c2e35942a08567037e1a64066876d18ea023c1d8802306de37fa048c16d0c5500ce04780911aca02e470b83b5006615c479d4033824200ca0dfc02d04921a42090c08f037e34d42a4854b024106fe05c8e171b4202446b28209058e023c11a82df19c20b14072c2ad135d00ce05c8e171b4202446b28209058e06fc67082c5055a0394353869b006634d411a89ae806702e470b8da101223594104808f006637b473e8ee51c3a32dc14681ea806702446b282ad1b4208240478033196e05cc0a888a6837f02e470b8da101223594104808f02da0e746ff8059037e31d478d86a70d3608846f682df1a6a00cc01a8cb7039a00e407482870516044c2198e1c806700cc14481cc85bf0ed401d82351da1088605c8e171b4202446b28209011e39f477284171c3a32dc11a828d1a6a07ae01881cc837f02e470b808f073a37fc1da8da101223594104802380b20174047816d1b42021c0048023007600dc69a8c0d04921a44783869881cb01541568f12817336840488d650412023c2b380b91bfe01841cf81230b0e1d1406680e500aa338422f8ac68247023c29f853d024337b473e8e1c81cb159c0f482651e7902e60488d650ace3684104808f00b203946f68e7d0756387429e874f017103960488d6500b2159c6d08209011e11ec5818b050a7e0dec75b81eb055a33841a6816d00ba1a940748cb68123023c1d88da10246385c1108469011e11ec5818b050b12089c69a81bf0a82024414582891c3a32dc73e803902e610cc6f68113006a03940748ce102420ce42b2837b00ae3adc74387470e8a391c33488ad1cf23c541dd8369099e1004279841f0e2e12d2048c1231c2e16241138d350a8202442bd8cb6812316241138d351b42048c70b82210122017c2f9869f0daa0b7c04345899b42048c70b822108d2017c047875d196e26ac14682891c3a34d401d85198aba0772048c03d007637b40488d34824711a402f808f1b420ed411781230aee1d7469a8ecb196e085470e828f135511a6047851908d2385c1da822f0aee3b2a234c08f0a3239f46f6828700be3684110853f012234d401d822708d237fc1bd8eb70e961b5416f853901150b7e6d0814706520b7a048c53f00be02442c4866e8a330a1c1638e1d0a3234d415485490af519be7178dfe8af7017c0478d351b4208542bd822f1c2e16247634091806a0dec04881cc8b13023c1bb839f075637fc6f68eb7006a3ce43a3457b811e1d7429cc3b1011d1466113803b00be023c1d8808888d3089c02f85811e963c0a228c4b708e507be28e8e54839304b40764123846a017c7a6411d8aa6076a048c69b0e8e3ada047ce0d1b42023c0f78dff08a211a469a8091004600f401c80371bda32dc60683790826092435040919c1a023c0f78dff08d2024470b8da1023a0ddc1bc86d11bd90476706808f03de37fc23480911c2e34d4228805d1b42047428c85390a9615246f68e1d075a15ec39f80871daa0d7c65b81471aca103401880590246072434c869f019a1a1c78d80f918ea062479880951819048e1248f3e823b024470b8d3508a2017409186d30b1237b40748035196e1ba4377866f039a04741448f470109048e0488e171a6a11446d082870d5a051c0b2816b196e371c018832902460732374c4131e291ab602e83b3010d1626228805d0d5a1a9c37986d31bda00d42c486ef0cde073408e8085045e359402c85711dce1ba41b4411d82ca05ac08e46d39b420eb4368c5510da11ab6228805d1c8e1a6c2c48ded075a15ec04381cd02ca00c465b4589806a3c542068413196e0594089457b80ba0eb47998087046e059408ecdc7051232da048cd3508a201742b2837f0a8215ec08e8dc70b161d1c723869b0be632dc0b280e9010e02442c4457b9b42008c01e8039006e37b465b8c0d082609242bd411d82d6150402e8f43010e08ac6b2805906fe1594228805d074e1a946f680e9023911a60f78dff011e38342348e170aca00ec35686d3044e3592369c03b06fe114402e80590da632dc0b280e9010e1a941d3853f1bd91b4e01d856508a236841b38ded0abe0e9c368c73501be3032356c45100ba02240428165196e0d9c2c4c3a71bd911a601d808f00ba08d41d9808888a301746d081ff08a234d401d8f431b8e08841048f4e88a3086410082151c2e35947378dc683df023c02e8e0d1b4207bc011803d007600e401b8ded1a6a32dc6068413049211a412484510af708641c286a088d336841bb83a10d42086470b41ef811e01747068da103de) (q (ReplayFast.packedGroup 6 0x2f645af80cf187115fe1bb858a89172b242458ae680d315fc72581f500d211d2742ce850bd918a618386288b0b0ddc2c24f97826205f27cac10b05513e4e0828f1315e93e4671a829a9f1f04241504e778b5e39da39ac4f90e693e3602d806302f53e2e09a836b08e903e61a583ca81eb03e400080f49f1316cc746412b825e04aa7c3c05b01113e160c1817d00ba022275dc49b08063aea350cded0d421b727c1c9c3059e2a0a7c0c1d51d193dfe2fc82a49edb2a0c16888be8dbb13542d08f6c8d6b09d4121830d09aa168405186b30d6a1b7469a8aa09efb09fc13e899a8af706442bd81929ef709e47bcc27d13a90476020811c9ddf01947774f778326064401f861a9eeb073c11e47558eaa1a727b9c04306c13dc600c81409edf09fc13c89a48bcb179429b4f6d814634d2359c5a11ed909ce35982729edb028c1294f6b84a60f3478dc6dd0d693b561d98ed49d930d147644efb870a3bea25fc55b097d07f603681fc918f100c4634e2d89f238b229cc2110a71014e0298f1a996f134465b4eed870e3bb237cc4e70df12c1626f8b048723011c1c8476d841a1db20a1c34302850f962ac83e48873156c21c4f6989da18ca0edc23503b53c661d68f1886e701b41b94eb380923aca7b3c5030942145a7b2ce5d07ce09627b1c1931e6202ca369c4f50da512fe1ac84eb097d30662218c189ec316dc73b43e58082095c0ef43d587aa0f942614f098b2e17020fec58103f910e6023843898630eb47844b2180ba03a40b2814084472c846188223042630aa618cc3b041630c2590cb21164608345954b1f9642080458f4f5f984230ac1028b22934f269c13c89b49ebb001c72a4f5b810e02240bb823a9eb300d42a586909eaf16cc0584e89802e3a2205bc245016d3d5631d8af29ea704dc0be4f5182ca02127a7c037010915ae1bb856a8173152414780b8885f156c2174f4d8dc61a427a5c03701113d1e251849d06d9008e0368022939f0f144e74f43870a1cfa79dc557007a0e9c79d4f3f88222162217c3a3085d0a7e022829e885f10bc1ac41bf843206fa79ec5630b153cee1ee835c9e731f640d288229e6f192c52f46bf8d361afa77cc04d02963be279ac69b0e8e161a337c1bd0cdd3cce2ab855508753cc6721803f1e2504ee09c813b00413c1e201849908790a7e14f8f069e4b132469a45f58b5a16a429b45f18be217d429b4e2d848603047164f218a5214742ff4e878a0e04c40cf4e2d84ea16fc71644bf8ab608a41af82fd8156065212ac4c1097e11ca128c25505fa0942463c49b1d0d19be0da81ad118d18b626a866f0c593c7e27686349e2713b40c84273860a09cc7684d2f969234bc1098cf09e0f15740ef4f0189da38c276ec1071e010f3e2648711079d3b4612182529d93008429883c09d6f17f46d44e87820e10f2734c1350301308e1628e6908e91dd63ba8c229cf713847184e659c860f8c73b426b8b7e09aa730c2eb0ebd385e26f8e168aff15fc0fb473b848609d439d4e538cc21b4271fc647066938be07d8e2b881203b270ec03901111ac627e86070d61386e28085168d5b04140c643f184d61ab41f84e178cbe18d2358c11f0c86389c0cd429186120a0c16581c705221ac412a41d98ab2076235dc4db0d75383632e83349bff15742ac86368c5b168426a862c9bdb13541e74dc78b5a39d439e4da184a60a54358c6c70d6135962f587309a6b0ee41e64ce18866129a65bc30b0bd618a239fc73f12d531d60e782a0981b155c1af4ba79c6618a2581c4e116052c1628086530a2d2c0e7278191007e029407d80208e630c2c39886288ef7137c3bd4a8d8ab60d7239fc73f03562a42515c0cb188126e61028d408ef7196c38d473f8e7e1dea3c1c2ef00f606023bfc40308e10ad60f182b48ef706b4564473f8e7e068c483476b89fe127428b475d87720fc239fc6610e7e13840c8833506220c3c0b382ef02ea145c27f80cb137228ac3bf8277017a305239fc1a911651c6e2d886348e231dec38d850a8def188430382830ded1a5e2be836c8893030c27d86210b7e0fc438687110ce6199434b878503361124321473d8bc617fa39ac5bf0c811a4e27d811f06ca1a4c0cd47319c7e0a52390c6410e1e0fc237cc10f03211bde3c186428de713e41b2860708fe100422646e989c20642369c6070c7d1aee27f86ba8da30bbc19a46bb892e145a356c6bb0e211a962be83708d431b743bd468d8aba0762343c3c1098519be3bc8707079919a602281d68c57154c0ec45f380d6395a0edc5530076076a2c4c0631c5509b6032826c8af700fc059456b8cfa1d3475b455f8cfa1d342b3858a8a73159c16d44b58082076a1a6c55f0699048e022812288d31c7c226445980860d6a1c8c3911e3d06fe2a081be882f157c02483608777025c2cd439d805601e21b7c52f0a3e17fa1a6c04906bd0b7e22c8455098502e605c81cc851710c43354005800a2e9c0708da0844315441d282208453011c39f422180861cd2104c3cd03f31c1c39641eb84523d32019c551006507a62b58edc824708cc2a9829903b904860368e6081ef01ac351408f8aea023a05ccf3501ed023e1cc8ebe80670e4c1ae40238b0207e2002c08f076200140ff80b9011d00160028037011e00cc6e38177004637fc030839f010d008e0028037011e00cc6e381770046) (ReplayFast.packedGroup 6 0x332a302c563070a3cb22e0c757019a15a40e0805904ca199c0f481ed0b8207fc3028f0b17393ec62018fb10efd41762708e8b20b7140c28b4c39987240f607080d9165130e661c80d516bd34fe69f903ca0b310f4546843ea0af00d478a4f6789be3d9a82ac24b042a1a427a8c05d1ea1249e0cc8926873b0e241ce5053893a2b1a828c1ab0346240a480c66f1201413e22f85f283cf09942cb81e6a09b0d341fb841680a715c410080530dc71b8c7ac46bf8d7e0a02825d04b06f60dfc5f9504b97e20e145fc44bd89b612f2823c24b1795405e02f803b044e0222673c55b1c51168e1e183fb19ce168a2f6c4110a8e17b24d9d0171365411682290471725119e2338696a093366c6c783791b09411e6ec83871bf141168228b9f06fa3792822c37907022e2235ec05904ca07a435e8280a087080c6a34dbd80b6021a6dacdbd06f236d2820c5690ccd40ee6db8dad070e2dba7dbc4ff0efd3dce271843a897b10ec25e85169ecf197c3194e2989b6125c7144d958cba39da6aec57506d934fe8208389070635da673c6491f6d31a626d8f668ec712343b14ab392a630bc63482651871254e6ae8d951a7d1e864a986d312d107263d08f7281fb03f40e4458b955a11f455940dd8b1640ec59480dd17690fa61f48ce696db2db41bd8b6ea08335ec1be8d88a07f36c41be8db8a06323bc5cacb8120622e5281ecb6116b60dec5ae503b81a6035c58a503984ea27c24ebc27904fa275a00cc019001602ca81bc0eb022140d60e1825a9f03096c7c0825ea06713b431b47558eaa16920eac1d5054123be4778ddb06fa37c2818c37b171523be1c183891b99239e26484c71529072620481c891cb23bc473827911c923be13e827511dd40be2768e43012a3d8a813d02706b540b62a8835ea057181c5585029930211f44c15027821a010c0c6502586ba003429b45b98a4a14c42dc5023836e234280dc009000e03127b9c7cb034e1e9a3d0c1af036e1e82688c55706b1339e2ab8f72968f392c11e4b4180763e1a59ec17b0532060210dc21b168e2d04103821f16792d1e10d822504222cf25a0cb410426339a10dcb471a22080c10d8b3c9a2335341028b72968f3444677820f168d120e24188bd08fa22ea4cfd01b133d405680a8ab0932f14a420544898912123456245538aa63c2a4cac995132d408626584c91535267e49b82751285265e4cf827704ea265a4cfc9cd04f6267a6aec26704c635726cac2691b29407e294851d0bf13e8e0e18fa2a03b22542448980924f249c13c827f1245249e4a18277124d3e8e29a85251f45406e13e8279126540665ec824f19f9405e0de81ad124d2b4626584c9098e2b4280ac47d15553ece2848e969eff0a942f08fb31efd120e241848915c9265613e827904fe2652809c5d904793dc60088f708c5b1684186862ca023004c0038114a01f13dc08f819a97db2fb40c48c9ea01b06ac4a749b3936606ac4954f919c4217fa744c4ed1f21231e27388c6948b139c0c949ad9fd23a2429b49a9948a26b44d482c91365040e05481030319402e15f82f49f7700247dd50098012001c0634fd39fa63e72803c019002603122f2ce350bca130a744ce89003a03127f7c8f303662922367c4f901823fba15ac607024a1b3c15a500589ca18d2801c1c71365400648c81a313113ffe0d5898885fb13ac08182fc920324040d981ab119d240648081a312c519d633a86d29ffb0c1c1648ffb9c6632da7fcc2e506693fde09a805b03010b5616a8ab68d1b141c76b41d98d1a0764318474384d2351a14ac3030529079e0e0874303cd3fd67c78fa09fe70bbc7064ff18d1e0c06121830906013b1e1d88ec69fdf16fc3ae4fed801200640894feb9e263cc40894fe9803600540624fe78032004c0644fe58b623f443184fe1956e3f84541429385060a4a7e4c39b010d3efe7e48a828253006400580b0824b13d47df40038252000c0924fc18386071411d48719f8221c27f1c03701613f861648a5a9fbf178430a4fd98bc23c8430a455984b215647ec4fdd84b601047edc55303b93f6601d81dc9faf14742fd4f499d1a0962024c0491e913f562a785fa948b3f5452282d514d13f5616582cf14913f4e005801301093f4612f825b008214627e7c39b08e13f3600d800d01613f2e5418af71f93181c5774f9b9f1e3e6c0594f8f8022001c05941d383a63e3a7e3c5f709ca18da245c48b117d3db67b68ab6848f091c3134fc58aa6153c1544fc395421a8454b4fc19046192c4394fbf8c0e190a7dec4e31cc53eee00380c89f5f3ebc7b44f359e6a07327dccaf515ee3ede3258ab6896b3ecc25a82a09f6b38b45504fb38542157415243f1818216fc27c83b907e13dee7bd8d419a82288a128c0a30b42094261ec23b0482017c7284b53987a093c61044e989d22d4a6a0c27904ea27aa5a9c5af0c6d09ae060826a969f08746a04b3d969e2cf410e8b529f6312dc21e4faf853a3c4a7d6c4ed1e260a7431b49b99f5a33fc4dc8b609f5b3eb4109821f19c91c8627c87209edf3dbc4d9827714452dae5b58d47040a34227d6cb3f040e2d327d5c361082e010c12c4fa98476174c19a4f579eae09627d3c0851e9e00e40c64fa58efa1b4a7d1c5f905453e8601b80869d3b016c74e4f9f965e18945964f9d80ba05027cdc00b02813e6602f81fa8b17)))) (q (q (ReplayFast.packedGroup 6 0xbac19a42e1860e2e9a16ec30b1ff50a9617082a4850318fc136ce730a15095e82d873e846b0ee4224422d845a036c0708bdc845b2d8c06f8b1883c3034406a8b18837f2cb406d8bb6801f003c1fe883680a7199c6c3403589fe11c200ec86f035a1f7a00bcd8b19f6093c5eb400f801e08d401a88290bb20cd2007c035105200740078377002e08b4043808905de014c11d401d801e005c1bb822d003a02240438231037e07844378487036a216471087b883c3143c19a41bf806a20a2029c52b002e0c441878e50806b007412b837f03c206fc1a082810a1e014c1368034850317640df426d865235ea12bc34103c20d0c0df850f04ae36b4029c22d06ee005c007808702d605c40294257868207841a183291aed078612b800f06ee005c1168087003a06fc2ec803502d605c4287805383c2014a12bc1bf003a0de41c28343065217646c44235845a08dc25e41bf897a00741168343037e08dc11a825706f20e141978d8884af0d0c1a0825706fe0cbc6bb4257865e35ea11ac34104ad06fe00e8343068206fc11a83292091095e12b837906fe37aa12bc343068237641c28dfc846b0d0c1a08db4844f140c0f4c4e10a2d078600e848110dd06fe00e8343065a06fc1978d6c837f0d041bc832f1ad5014e00e8343068221bc43084871f62216201ac341006a0de41bf8db0806b0d0c1a08db9070a36b200ec035097a07fc116834100a6078411a822f046e09b400e8daf1a963704687822700b21a6406681e90b9e370a00ec26d04ae12f411681e1046a014c01a81ff002e003c1a0801d050201642b882dd1a4e345c69685430656173c694826503d2165c35e86a70d5206fc122824d0ea61d641f58bcb1e12309c05980c70626168a16ec035050201641368257097a078402981ff06820b746f28e0f044e1a6406681e90b9e384216ec26d097a08b40f0823500a60b74125825b0fe50b76136832b0502078402988290b9e0c447058265100d0a061368257045a12f40f0822f046a014c0ff8017068200746a88ced1ab6357c125822706561a74360828104c2173c4a980c9185d09b612b84bd045a078411b8d6f1b360cd4196882884af17640f0422784963d620f0c22703c2319406c8d90844f078401a834106f6313c1a080d91af1078600e801701920c7406341bf8ad2170a029c00f003a06fc1f185d5016617342eb824504ae014c116801d1fc60ddc00b905d07fd014e01a84bd03fe08b41a080530aca0dec6278d791a2e377c6f282670a82161c3a28749019a1b043b682811aa20cac1158dae80a707fc6ed8d911c0a38246928c651eb2099c029869d1ab21b041158281065636fa0dfc1bf0baa300406f8d90837f00d41a1834106f6412c06f8d78806b0d0c1a08dcd045a12f40f08d55045e37c41138d1d0a9600d46c3822b1b6e07fc007801d04da06fc21a905517f20914291426d801e0ddc00b822d068612f40ff81e11aaa08ac6db8d87044e34741178df10682373404381470a961a7c34d86d50e8e0ca42c382dd0ac20aac6fa826d01b2316a0f0c343097a08b41bb8017001e0d3c68e81e11b6e021c1a18d87068237340ff816b05de335c02a83451bf20cbc41443458ba2175c6fa83451be507861a1834f097a361c16383431a3a07841a08dcd03fe08ec194854b006a173c2ea8df51be6099412586bf20a9148e05983e31be50d3e25e822d046a08c40ff8377002e003c0438147068637c42b383411b9a14fc6c38db70a46003c194853303be0a1c1a745338686361c6f880d918b6159c12283431b6e361c19483411b9a37c429f8017003a161c3a486c11dee0a0225ec00f002e08b41bb8088866f0924601422d866e0384116434584961b8c0f4422d845a0cdc1a183411af20df46c3422d866e0e1c1c0834106860d1c1bb852b0a4617542e78dd11aee374c1a2903b0b2a0d0c1a081ff045a08cc6a78d15009e00a42a2824b1e9a07a21a2c4bd06820d0c19b83470bb241141a283770a56148c0b185950a6621ba25ec33706860d041a385d90baa0d142d2434791de0e041c583871b9d0cde19b85d910f20d1a19bc345097a0cdc43c85d50b4b21bc243900510b10cde25e862306860d041bb852b0a460cdc00b800f003a2e045c583470baa173c2ca8f1f172e2d7c5cc85430b2e16945b88755168a07ac5a88e770b821d442d380b116291d562a1803504961d5482a45a58b2e0d045c0854306862e2c2918337045a08cc5a88b450b82092c3a885a490f30d0c1a08b9d0f3b0de41bf8b82897b0d1425e886e8a6721e43ce864f0da220a225ec3430682411443c864f0c9220a418a887e868f0d0c1a08b94868b0d041a2834707020de42878b5b07f60d0400b800f01b2037c59284bd16210d1e1a2834106860d1c29985d5173b2dfc3abc38517190d1e2878345068e14ce1a18341070e03846bb434786860d041a283770a56148c5bf8385171a0d1c2ca44bda0ba3a321a3c343068241141a28b5d065e20a41a0834316fe148c2998e17066a0ba42fd84bd1e7e2e421a2c75706860d140708d86868b0d04007801d06fa0d1426e84e10162036c5f94345868a0d1c261850306fa005c1a0801d018e035462747578a1e005c007801d07f62d7c61c80df162a4174058450f868a0d1c28785130985170e02c82650b8607a207ac18902b203d2333cd990896) (q (ReplayFast.packedGroup 6 0x125c371448189b612022c4c54f1d59066e27e819a87b30f642c446b387363a02313cf711f35075627a86f6821304240ea430d861a1aca246c6f9204d074e17681d2864f194473b42638fe2205c13187f1091a1f7c81a859f0c4e20243fc81ab037206f43e0878f10020c6471084e11cf61fdc0c887f501de1ecc19346278c4e1d6641281b90f31189e313831d0fd1189e81a859f0fbe38842d984e11cf606443f980ef10ea0c5c18e87c70f861f2c193c3270c4e1ddc36382948b6706ac41242638fe209e4131882484cf1e9c3c487ca84c7070c81a82590b66003400d80b104c2071413b80d901c20c4c7f4826704c6174c1998fc084c7173413142678f7e06b40d487eb0f1a1ba43af866102e22cca131c26718ee098c6b346db85da1d621a7c4ed0c6e149429a8fad1f220bd2106c1c5041a0d3c6a382071b3d0d3e10082191ac502be00d87b51c861b6c32380af09da0d3a36dc80f104a1ed440788030fd21b6c0de831d06320c84780880d10022054439830304f20b2419886df0efa202a14ac2c905060a5240bc5b12069203e00d880f10271f7c062480f8cba3654276871b0af502be78f80ae9017212439a88009007006c26f87b50ef6196c73b8f628ffb102c34347ef893a3e5a3dac7ef0fb6068c3da47ef86261e2441247e98fd21f2c0de87d88fd306b40d588228f231e4443d47e783860a9a3cbcc3d01111d660e187588f23192c43a478983661ed23acc2a102163e8a36dc1b9037a1e5a36ac4f10c811ac6327864d110116e63298f6886031d64435413d817a310208cc4ed032903161878301018a0c441898015003e16e417482eb027a1ac40e287ed0fb6200c3cc81e30232330a358c8030fe209c43f645b98386031415082a30626149429a8e0d0bf2043c08585b90fb516ee43a885510d516e63cc81a10f6916960e281c31a12410c6ba4301861e205a062c311061e149429a81c30602031431185a50bf616e43f7880b0fee1fa413881c71a0916e606285a506020c4440185250a6a188c2fd87ed038a078c6a182710fe1169618788170622200c2dd80c50c460c041878315062614b429285350c2a17ec6d381c51a86005400f82b3055e33346b982ef0279031606283130fb5031624685a5003e0c3c00a8313027a0c4400d80c5062a14b429a86150b7206a43c845b9838a02f42dc85bb84ea1fc22dccc2b18860acc60a45a5891a0c4400a801b0626031418080bd10ea169413a82771fe61f9a2d2c5250a6a31040d185ff1c421ed2246c31110050f562df83cf81861ac2133c5bb0b4a099c1328c32860317a41808f6706261f6c43588590cba3da2180c7f1079e16e443a83cf062a0c3c18883130fb6061c40b830d0c3e1fcc29a852d0c2a17a40e28015003e203c43d88030506090c180848d0d1e215443583d5028a217408f8607201e33141318cce87ab138c201848109fe0f521e7c313062a0c3c18883cf10ea1f6c1fd886b102e21ec18a8855061a0c440c3880f1006090c246c61f05061b6c3c4873510950f3e43787fd10661fcc2f485310a5a149429a86d5079e21ac240848d1102204c3f0881b1012218c184818709fa090c37b85bf109d123629a852d0c2a21042d0800510f6205c303885c879f1fcc4308e210f32123443a884110aa0f3c278887a90df1fcc26d84e710d621863ed8859834e1ed23fec3f907fa21ac43a884110aa1a8439d87fc90ab192443d4837801a00540424829979e2c341028bc48fe721d43d9880e86830d043f98d43040a2d9a403c3fd0b2908360e281c304191ece2f588548393072479c87b28fe7085c1008b568fbf00340e1801b1eae40d20f0c015003632ec064c31d019106fe0f081be8413061c27d8208815f003400d80af1ec23f323e9ccbf1a4634723d3c1ab03461e9a3dcc4cf046908261dc82088edb1db43e080bf0ff91db605e80c10fa51d7641287598c9e21d22cec5a90c6a12ec2ce460f8c1e19123aac79d16fd1d4e008800701610fce279836507e51d462a78e48846b061c11a460b8c1e182c29b47499f3a002c04846458a0a19123a1c4e11c351d06040807d0041157e29f804f0426157c1ce400f812a00fc007454b8a96104c82b472180ce395a371c4ff1d89166602183e906c2156c31b45898b32025c1e0400f801e162236ac00f204904ae007812a8d83003c581413b801e04ea2fac00f0be917c600785f0895f003c257429b801e0a6a29bc00f0a6d008600780208aa70cec82042338466154a35fce550a4e0f02019ce59000e00ca354c0611d8515de01e835a845f15dc1178f988d3f01441c08efc8d3b274405f89328d333b6c11e4667807a02422e1c03900ba059404344818806125c21d401d820a31d2007c481003a1384007401d90de06f400e45c18a0219122d3cf1319c23da200ec01d1051169662287431b49148e6218d4504d2368a25ec741097a085410c82011a9912f625e8203169d0076189852300391206291848110dd168e0bb816b08e9161e1dc85338b7e0304390452b82ee1d7a287c2e50ebd003e287800e8a47003c288850f8a1a38d225ecd39040e35c223cc4b708f108366848d33041a33d2243cf6908663c4a240c1b50f711126060875c886b13b478f834f9cee16c47b14343868640fc5b943458cba1c6a1a1cb6d07060e246d643419a0a33cc1058b4a8657) (ReplayFast.packedGroup 6 0x16923a0c7a9105e068c19087cc8ca7137c32f8516895b131428b81a5095a197c3d484d7103d12b625687bb09ae21122fcc1a5104d113e19f833b089d152e3298e6488e713fc23941a5834a0fec421453386da395c28e800706b9069629986550bf214cc32a81a50e86152a38fc35d09011c5632a87428c1719ac30546db8caa0db434b86da8b5f13f42d746c19d0e04c476c84030bf711c42be8ebe8b73137c2dc45f9834a089c2fc41ef86b60d6400381ee8a6717ec0d2833d10fa06cc3db831d044e201442686470a6517ee0d587dc8a97152c3ee45b98cb6145a0d2c1a510fa16e42fcc1b30f6d11a625e84688b7317ec2fc85b90d8239ec10688768db7171c2e045b989aa17ec2fc847b06720cfc19d833d063e1b6c73d885f10ae2014408884d0bd613cc060841b0b720fba36dc5fb0bf21b061fe84a68d630ce419d8075071916e63858712841b195427085010b723c7c7218f210aaa16a42e683d9041a170232cc51f078106960d285f9893a17e20d2c62108f60f0c1fe8339067e0cf442f84f50bf6129c42b84cf0cb20c643ee8187034a1b643db87131cf6106c20e881101de17ac78988768cb3215c42f84f50c7218841fe8339067e0cec19e86171032181c226871f0e2a199420e8185160203bc3db860b88b21d6a2fdc4a10bf306e43cd45f589f2211a2f8c3fd10691796004835c8b771f041ad45b384f20cc2227c4bd0e3e113a26cc4d906720cfc20e80f10f3516be27c87d48b4b0c4c3f241f983f20f222a5c1a50f6d14de308847489f713ec27e88528a6b0ab46aa44ad89b213543d644238cb2145a210c3391ece17a421080ef0dd236543d64421884212b421141d183a2164412045319f7214b4327864d15f514b67dc8abd0c922afa292c5b10ca23c7a25ec33d067e1992257c4af059a0b4452544af914a0b24457434f94b62b9c2f58af486830f746884333848609d41f8430d84ea090c36e8f1b06190c061418d6485f71ca43b342a3806e016c74681c31f41003e147800e8537177c797400f9d0a0732006c00d001d099e006874084c70034305420d801a17920f0c00d1d1104ae006812a8277003409d41c9801a17d20e2c00d0be1070e00686c0818b003425740af801a0a6a010c00d0a6d007e0068020802b0154775400d802a00340628758801b07140f081c3097a1764006401583920034323801f0fc207140f081c3002a12f429a80af1faa1e2471083008393070c00a85250a6a0a84151810b015e17e200fc825038a07840e18015003e12f200ac01503921e247808e210eb907260628824802b0314133801510490316199800c802b00340f081c5038600542ec89b8802b03140b88325001a005432a83210fd10056192800d03c207fc00a86630f1213840c783fd1e9503160b88325001a07840ff8f1305e6196c18c81c880370ff4044400d815e078429281c50a6a070c00d820d018a1f6481a8315001a098c19a82eb0b7617ec17d83410fe638843ef426384c608340f081ff0a6214b429281c5002a14d40e18311069e0c4c7d389ad0eda105658f820b042e307a1a7c8130419098e1068335001a083406281e1206a0c543ec81c50386006c13185bb05f617544dc42fb82e21ba41f18fe284c708340f087d903fe071400a81c304c63d3c4dc4263841a007e06285d52069003610680c5048a07840ff81c5001a00540e182630b4a2dac00f817101090836106826783c209fc412420d85f607840ff820d05f207140e1831b0f2220dc5b5420d84ce07840ff852d0a4a07140e1817116d608344dc42fb83c20bec2d243018fe60d3c68242fb83c207140e184150979099e00f81e103fe07140e1854b13720c043c882fb106e39ec190826685f707840e181c5137212f40ff82fb05e605dc18c874304cd152e00f841583c207fc296852504190d3e0f081c51a86080c6b9420d900e0c0200fcc9703c207140e18b6b0b4a08346a38d0903fe14b42928015003e16547788377076a0e846c28d9b1b1e152c02c85710dce22b478883691dc633442208dab02d63bfa05cc415006202e20f0c34f037a07821a7c7ed0f3220920f0c34f0b66065c3f687990db6078441186b10fc107862d987ed0f6a140c270874907fa078437485af044e05a422b8427094d16be1fe81c5001a00540e185d90b5e08f40b380868db70d3c2d987ed0f6a21ac36d87ed0f321d6236dc5250a6a1b6c2fd84e10f3207140e183211c4206443c887f31b521f6c2d7c1c503861f9a1a7c5b30fda1ed43cc81c503860c642d78f1f069e1f9e2ec823a8b5f1ed47218817001a006c2d780b28b6716cc3f647db82e2404a2d9c7990b661f6a3ccc7e705de0c4c3cc81a90fb51f9e0629035038a070c7d447c78bb231a2358c7c706421ac23f0c27d04c51f660e1825901891f2e69787cb1ac208145d047cb843e081c5aa47c78f961f8432787d88d631ac443847918f222092388c4cb0e2232da3aec5250a6a04142fc87e68e93003400a801f00360fec76444738806125c23943018eba0c0441146b18d6220b4324882a87270e4c11443ab82da1d22045c03d075605dc04547c3871e3afa05cc0e701711f060038e568f7f025c1e9859a8f673c4c2dc843316091e9e17286168f3b01340a98ed31e791e3e1ed83d1084b1094261478d87021e722cec6510b391bde01c8f508dc7))) (q (ReplayFast.packedGroup 6 0x6f422644538a120074226844f8c8e0fa4298444d815a2afc54c8a250b0e2a8a076c2f301da041435681a5093e0ffa1f6c3ed0cc510fe07681050d5a06940bc82a1093e2d021f6c0ad0b6213b472190331c46096c052855d07821cf21f4c4ed1c863c7c7b483d90b6a1cf21e5c6a51dad0d161898e90850b03c40f884ed050a0fb47108e31071a18d47b485551e4217fc29785e1062236541a28ff3205e0cfc18a85cb07ea30fc6228f5518850e3607881f10cbe10fa19ec30f05ed0c1e009800702250a1618981f188a60a1422680f11c8607c414bc0a70cb610d20f8c0f103e21132142c44f156107c632d877b044e0cf4789902f02d232ea0f5c1eb04dd079e054801e81e32bc423483ed087e03c40f3875f05de0e320f3c499156103c60788311087e11a41f680f10cc21b4425e40f19562113c1e5843f063e11a41f684e11cf60c740568e210386393c0c8841b0bfa11ec04e80ef15620c1c13f81e70c521dc43bb87790efa1c2c363870701c206ac194894d12ea261c494896d0e620a5c14a84f9077234d432083e903e201ec142854501e22d5a1e5c3cb08d112f651e82771381126613e8a0487970f2c558446995e211a424c44ad8ea63a2a24cc4990346260a234c31308d11266234831108d20c4c48b843f07da388473d841b0bfa28f44c180bd1455114e2298ab088d32ac40d98ab1087e0fb4234891708a639ec18c8e2103ce29645728ffd150111ee26884d5159d11a619084538356260a1e4c34b0791113e0d98916887f10fc226441b88362962226caef037a2ac221fcaef035a0c4c4c1441b8bd62b92204c40908350fd61fa8945018225d221cc43901460284474443993ee027c4854421820a05f220ecea91a690fb61f688bc839f073c12d41e78c962bca078c0f103cd106e078851a881303c433643ed837222f41f681a913050fd605e80bf145d0fb61898ab087d316f431e856d07d90f2e13c8a3c878f06b40dd8892871b281413d89c0867f0cfc4e9827b13450cfe13a827713310cf628185b90cb60ff42d3433b89da0d1219ccfaf06690a962ad8358822f17142ce40f181e2045c43642578ce2114a08bc1ad0fba0c4c08b41a187be03ca0c2c1a1097e061408c40ab814e02ac00f41f98a9e153481941a5812a05ec7c68037003d03fe273840301fd06860238229181a40ca0c2c3e9206503163288f1f1ed216a406281398b8e183a07fc499087d03b6204813901fe03b208bc1bd104d03ce27685990232011c21c83610aae40ca078c5f901e203cc0d080f30bf20ff419e81171076169442980bf0d2606120d0c31510cd0616187881c822f0c542fc40f38bf2069419c833f0c4212b427a8257030a134c0fc8713022e068423f844f083a106c30380ef01e617a418987c9054a1f120d0c5f907fa0c4c3e7411787fa065c39f8257095a06942698185034207e438986fb0bf20ce419f833b08fe0e341e5841d00e2045c08f80ef01e611a40bc82eb1021095e3db83c709ba0fd425684f50bf206941fe831304ae1f3c23f844c84af0f1c26e819101de16bc1fa84ad034a0ff419c833f030e07e4389825708390f1e1fa84ad09ea17e40d283fd084211ec1e388310f5a11fc270831308990f1e1fa84ad0bf206941fe8339067e0f1c0c384d70e0a1c5c25e84e1062606443e780ef08fe107225ec4bd0bf1135e2fc8339067a0f2404e8e4f097b0c4c3d143c787ea12b419c833d03f21c041e383c90b3e168404e8e4f04be1e9223dc5f906720cf442287bb1c9e0c4c04e87e30792061c0fc8700884312b42d781a507fa137c210825788f611fc12b44218bf23d9c2f48e170b3e069419c833f067a106c389871903f21c1c0c383c70e850fd625684bd034a134426784f50bf20cec19e84d707f62114189831108421f443fd8713018616fc38583f489af21446ca883c897b069426884cf0b5e0ff423f88390f56399441844ad8c4216bc2fc81a501e212f43d884ad09ae133c268883f1cca219226bc0f10bf20c4c3eb81871c9e027419c833f067a1cb438383c907f620fa25ec6210bf20694078833b067a061426984d7097a1c3442383ed0b7e0c443ff44d781e217d2226c5f9034a0ce419f833b032203bc187841d0e261c740fc844d030e181c3e444698bf20c3c3c941f9867e0cf431084f50db106960d2882703f20c5443e444f867e0cec23441f983f2113c42b8e210fba06a43cd41f983f21eda256c0f109ea13f418987d683f3113c31c862109f60fec0fc8842889f0c4c2fc43cb8c4213d422740f187f6210c2f885f9095a127424b847b06720cf407887950d621bf438184d70f5e393c04e83c9079613542cf8e1710b5135e19c833d0142135c1e440f1895a127423d8339067e133c37f8719083a03bc37487b709b203c237fc5f1095a127423d8339067a1bfc38386b1079202740508e4f0f1503c626985f9095a127423d8339067e107420d80f10bd23d9c3cf475987fa1cfa317c341085e18ba0fcc4d706720cfc19e8185014207e23a4c38b0f391d06159814c895b13fc25684e10a2e16be33085f889f713ec3ee44ad87f613fc0d28339067e0cf425687410c4216bc3d4881f030a02841e487010db213e441045af8e8213fc1fd84ad0f6e06140d187430142188419c833f067a07e418985ae8e870c4c3e84741834a1d0418a87bd0346) (q (ReplayFast.packedGroup 6 0x12640d3888d061e18f2241c1bb078e187422085090df21294241889511860c3c09f8617114e047c37d463d910a0f54443461d8c7a225224cc1bb11290f1e18a8fb2835f148428e861c82730a0409c81af078e0cac07841af827206bc0d68281093203b418a871708d21cc439a858712711cd638b8281062a1264234873b062a03b423487311c5a25ea398c9930e7624fa24cc3c309321cb678081b6835f06b40d7427384ea3ad20d7c281035e25c43b781b7836a23420d7c1390932365438b82810a123a3c13986f9203a0c5423481af036e1c7627884cb04d909ce0dd8896836f06ec44741af8376226209cc139050206dc0d78982836f2ac409cc1ad05021cc40db864d0c9e04e44c841b78e621c7438b8281036e1cb4468849912e203b4082818d013a09cc49e472d931e1cb4811473185022592396cf010931193e4b2864f131d1c761408fb30ede19ba38bc281035a2522370c949035e2892362c5291fad0a0614081bd0626292a2e2cfbb1b790a0619086c5037a06d41898509050214c478089028503240c55f83191e021dbc8108e2109e2171407690150dfa0a022e2c3191e021dbc71086ad09e240842f78e8703e2405428587370e721df43b986d30b8a298a36bc60711f11b161898ea48d1f22e42c388b48c6f02b445c8e2d113d187e3268a5e8bef17dc27445ef9f76186a149c3210a61091e14183090dc2091c36282928b33126c7a942478c3e1b7c37086d70ee6091a2afcb7502ae328228dc04706b90f3e49d83cf129d0d0e28e836c8437086c1a144e589ca18da12ac47b04a90cae32e832a83ab0c2412181d486870d0c4db4405893e157a1e7c1c712550b5616a8a5a808b13b46ff804484c7146c74341d58b7e07520e2c1170ca20f3c2cc82630bde101209cc651027207122afc2ed1c3d15261a78eb685ab0b544e144878d1e403a1e7c49b0806157a1e4c8bf090e0c4c45a8ea7079e198435d8e4f06220ff404e873f0a9222ec45c83c911451c4e59280d916b50f3e2a4831306220c3c45c88a30b7e22f445188a711720f3c44a47058da6389c80743c987923aa43674487915e22fc45a87130e2e1c7438285031182196c24385b88e2f1cb4389c6230e3a0c8438b871311851cb638e850311821dec2dc83fd0366129c44584df1e62390c8178e7508ae32ea38bc717118109ce2d08ded04e61de2389c31d0e251c760d588948793133c1dc83c8859f0b3c45347178c96230a389c8a30b0e22e2382c1b3111518de31b8fc71fa11c0e81883470ea9152618a88c2801f1524007470194ca0d9453046ff945204647684649923a192448f46fda05629aa37dc60719b91b6639b86c78efa289455f873515451ac636989588ce325242df89788abf139479990048933126418e855e8cdb3c94551463d835e22ba318c0bf154518a6506864d13d907ce0f9826e8c1f24b40e3893c8abf157c18984988bf7028c05088ec8bcf0c544c8448989121d8c45942a385463b3220ac4151ebd008e01180688b3319442cc442185d6108200ec2ed003916b602d8f4e811708ac0454305860a38ca0f2c21d03c9071632881170bf6071425c86310b5a072413185e68bf7071431945f98a1214c22e2ca6d1bda27722afc1bd0abd09b613687348abf03b47d981bb1152228444e88ab06660c8445841df9532028c4f64119a07228a2022c1df008a010408c42bd8712157a15dc0830b261712011c023057a0aec23a45f59cba3d9412d4591817a02fc5194407880e11d22b6c56d146602fc4a440218b2200822f8cb5d019e2f5a2e3cc3b16c2033c5ed45c585de08fa29bc02300d204dc29b45bd8a4238ea080c10103cd101e2038614887b00f401c843c8b6b0174030877e80df0dac03745af9db61a9416245a7817a169a2cec5af017a16722d7c97d0182252a2d5cfdd04bd16a607b846e8b4f02fc51a45a5a00e406c089459d817e28da2ccc11704c600842e386448adb030405e89788aaf299c531834b14c114be2ab852f12bd155e05f80c1128507ae12f825b1f02176c3a981ea80d7100c237806b1dad155613f89a68a9b1844162444f889e263a297c0bd143d14b61a6825c8a3704c428385fb1d7913ee09a812d09f512be2d5836f20650b5e16b84af14d5105e20b83b685af12bc45382d7148d13f65258abd0bd62aaa27dc1e71c850d861b088c688a312e422840ff9e0e3aac07f4361951a3aea09dc51d0ae60d841db40a9814a02a409d44f9814a11ee09a847a83cf02940f344d98b62097a26bc13508e201840bd44d380c23f2225fc3c10a5e149c30a44bd8b6240ca25dc49f1f15113609a878281db06b40da80ed089a234224cc5091d29113e4c085eb12a111362278311089911ee096801e889f113c22680ed06760c540d68469932219244c74453825a03ec0be4267893e099a227c44f062a1132227c1ad015a03b44b881ad01da114c227894888a706b44c8444f81da06b42c3897884cf007c1338e68889b03b421fc1bd07db06b44b243e98b0e257a076c31d062603b204dc0a5013612ec0c940ed81da3a921a2c067003d03b67438131068a38841908507037a1134076843f1c420c842838509089e03b418c8e210642141c28483ed07d217f45558a6b149626d455e85eb0596372a076ce87026202b418c850901d911360de850908a60bb41f683e90a5a) (ReplayFast.packedGroup 6 0x27220d6cabd0376191c1438f1f0b3e06d40d68e211c8602740de81b7155e2a744f883b9099e0c241e68f1b0dfd06f60768a9714462aa44f583b9099e0c2413a82431ed506ee0768287037613cc06581bd1c42078418a8af913262b64576859d0cc2061c1dc84cf08022bfc1878665090e2a2a0f0c0cb050e11047218f131e6203ec32e8ff306760c3c0eb8f8f028a0c542ce8c29183a078408f827083c3278c0e389b0837b2af40658e431c4202740de865b1e3e167c0db8969155e2a742ce8401099e2bfc10441bd81da258c54b8abb155202fc32b8401099e3c7c57f859f041106ee0dd81bd03c20c5457141e18882390c32e902f00323e3c1878145062a16744be8a7b023e30720decaa5035b2a9c14381b7035906ee0dd831506762b8a0ddcaa5036b03b43bd8525157506b60768aa0834f03b457a411795ee03b60de81b501da3a7c08b8311037603b4457411781da06ec4518117034e18dc1f641a787da228c08b868e81db07840768313094903b60f0831301d904e62df82b481db07840f181ad1c4226040d681170996188c09c80ed01e213bc23e850b0e6e1df40d3830f0ce907860f18903022e188c09c80ed01e213bc26581a71c42078418e835708fa06b40fd41e1822e04e40568e210c4603b4078826d06560a0420381e1153e161c54a432b822e188c09c80ed01e23884056826d035a25741f486e084db06b40d38969155e078414041fb8a160c5c39b877d0f41078e0fd81e3123a07ec0f1850904da1b64444426d822e04e413683278cba0caa136c1fb1206078e0dd81e31182078c13683130dad09b608b8139015a388456880ed09e20c9c2c5831d04d9078e0d681bb087e078c752843f822e04e419d8469063a10fa234c117027203b4710833b202a02b447384f1034e18ba195c32b0d8107ee0d381ad03f619bc2e441fb835a06ec0d38afb034e045c0fd833b02720c4c44c4407944e078451043ed834e230a0fdc1a7157d078627781170989069e18a8321087d03ae0758112822f0fb40fd81e1022e06ec0d38f01080d0fb60fd81a70b99045e0fd811683c307840fdc1bd034e0c841f64117834e045c30f8a4a83c317e40d3c1e1035a07ec08b831105021cb40d341fb835a045c4a883110501078618a8117035a0c441408468822f045c0f0860f03c2126408b82870c8e142429881bd035a13b47b484351c42390c38d8f2106de025431480af12ca0c7474383190c0207c42f882750916030462141e1835a06ec0f081e3862622520f0c4990c8e0c3c71081ad06220a1c32484ed1ed210d419d8ff303c23c8400881fb062625240f1892c8c9306b408b831308d1126608b85cd0c920a1c323864f0db21b0424c46d98a121b561898e8e8d831b447f2464f8c9e0c440da81ad022e23c4487866f0666244a337c31311a9193e32481171b2a1732326c6ed0de517360da85cc8c93045c0da86488c1f06ec20346019486193451245f195c2193455145cd9206193448f44c784ee09d449043bf898e245a0f0c6010cd2065208bc315064206f430782870c8e3ecc0d6866f1c863c4c7b48f1f1cca388404e80ef0bd2167c2f883bf03e2141408b8f691e3e3c840f085cd0c89183e0d683210c9d078e307895903c624f2336c47b1c5e007a138c93f038e24c20f1c27103c63392203c407115d122e2458abe825704ac0cf43bf888240a41df89608c7b0d2c39f462f8db2142a15ac28305690c0626883008917110437e411993ae0462106c50704191226244848a8c5b1c5c50741a7850e069a07fc4e701fd179e1d1862e827715f409d420d89361b020dbc7b30419003e018800e827306b409c8e21036d133624d8182827306b431684cd027219b437d86d7196e1dc43be81ad0c7a13342f386d5062219c236bc1ad131d06de26681b68cdb18f4266865d1b2a1b5c7218ff306220c3c7c781f5035a19b2381c1c7134119b609c804512a2183c49689490cda256237dc1ad12a11b5e26684a4866f0cdc80c824d208d0cde69383371b251ac63348f41030519d64c886b1130519b60f18cf48c7b06f426683ec899337bc7598d36877f1324200841f0e321c1c3364357835a2582193c1ad12cd0956282832709363aec4638fbd06ae3aac1df82548c5b13344c04437886e0452165c3b90c590ad616582b485930c0c16444cd8642133418e8313037a17da136ca2704da2a922fbcaa3144a38b44f644cd837a0c4c55f42c9859219d2263c6d7123d131623e8710827304e426384c5099a17dc37c81bb035a22422fbc4c5110613362628287063a069a262c1390992131c26684cb098a0a1c71881ad0c7a0a042fb88c88c7b04e42628e31063a0c4433745f791a617dc46645f1837a257209cc2870be204e230ecf0d1cde0eda2f8c31d050104e609c843e8b9306d40de8904827304e41438311034d04e61898138893306d44764139894a1dbc37c85c90c4606b414383110e2e04e422084ef20520c5418785f10932142a2f8c93f0e3a24e22e4c313035a0cac4c744a5835a06da24cc7370e721df43b984991bda25544b686d312e512664ad89930da62612241c27f04fa2672238c0431519084e6a18b67042636721a3d0310e060d1c3c68756880f193446141f38b9207ca042c05f0109035e2f880d301ae2c4a1e3c40708e1069e09c8717050206ec1e3861d0906))))) (q (q (q (ReplayFast.packedGroup 6 0x78e0dd8e7b025e09cc190829703c63cdc52f82b513b638b452a4297837609cc0978e7b052e297215ace7b015a29442c38a5484e706ec0978273037639ec097829183562542139ce7b1495078e0dd8e7b025e292a0eac58712ed06ee0768a3f03aa0c4c22081d506320a4430b81bb04e6188c298866303c609e46d5429186420752139c0ed025e0a420eac12f04e609c40b481d501da0bac19a8647131203b405e8a830e0a2bda148cf9302d109ce187827181da09b67ff81f683ab06d418a81f682d303b452d413981da4032097c12f03aa09b43748107147504be097827103aa09b4270813906320c84374816904e50a061fd8f76825f10340ea826d09c204e418983190a0609c431182870386040c1908191002204bc095806500ce0a04139864b148509ce65b877114863e9450d41d584e6075409c827104da0c8418c82910dd2041c15a42918c8e31a415b427383aa09cc09c827104da0c8418c82910c962b8450683fb061a2b5a148c3fb04f20a420eac441027209c4136832106320c4c1398623050e185c24582ff0dd2041c2fe84fd155e299c4f48a9f160e075217fc13904da0c4c138832104e6138437482ff02d3191c113816907f60c0e7bb8cba85ff32dc363877084e704e4138826d0642138418983190a06188c1438147015a070c710810303220044097812b01760194033828104e60adc15ac27905690ade3258aea856b29f41648aea84e709e426885eb09c20a443258ae115122b5c1dc827285233ff45448a730b0e29da140c4410c2e17f427e848b1ad2338c70084451c26128c0ba8701055a3722136c0ed04da28fa139c40109e6064413980ef052a1b0c365870b0d9a1c241f782b7088a107a139c0ed0326064404e80ef052a1b0c36486cb0e161a0c38483ef01c61a7c20f426d84e2188c09c844104da0c9414885310cc609e418c8617037636aa0f1c0ed03c62aea138c271148204e415a80ed147e09c613883fb04e20a4413982ff05020c0c5058ad506662b7a181c27105220bfc57d428184f202b47108afb0c4213d456a8ae905022b7a17fc139056b0a1c14b4273852209c409c831306320a1c2458297158213d455280c10b7e190c3c286b90ce609cc22489ef015a2a6a14bc4e10a0638847218f310cb61dec7b48dc71e3d07262f181c885230c8409c42818802133c36783f107721c3417f866483c7078c7da89ea83c703b405681e284e303b409c826d06422bd409c8279050e11042768e211c8609c43238e650e363da47bb8f8f06de3c8418c85cb015e39440dd852284e303b409c832506060a1c220831903763f842d986df0efa045c27a863e84db04e40fdc31303ed078e54b8587154101e61bb80788273078c09c81879c42260209cc1e303f6264427a8139030e192c65b87710efa19c432041fb8272188c143844103f6078c38a83fd0942032c36d85fd130215b44bc896b0bd60d9462f41fb81da26240f1c1ab030d06de05e82791455061e7108187036e26020c3c187062a0c3c71081b714762b6c57583d514f906de0c381e301961ba43af817102ea30e423f8758830f25940f18139030e0fec5128a9915460c344f641879c422aac09c81e31c4213840c882870c4617f427e8441144a02f40fd81b704da185c245818684db138428086550a2e05cc065825381c22cba0dbc1391c42289405e8287036d07ee09c8a2509a202b418d8abf03f62a620f1c1f701da388414381390c4617f41a78441061e078c18a86170376061a0f1c441062a185c0dd8da683af03b405f80bd146106f60768a3e830f036406f80e118f2303c0c38baa837703b47e541b78c46078a0c3c05b1d3504e60c38139035625220c3c187131e06ac09c4187830e04e414381b703761dec0d5899112f224f41998970836b03b47ff41ad8356263a0c3c0ed1ffe04e60d681b5027229040d681b50272069c065830f030e256c4bd85bf056a394c4974187861e18840c385a7037a2a1c1ea8283201e3fc450041bd861e1ba47108639088202b430b875f02ce08d453a8a790f7229fa09cce21050e11042768d951c863c4c79880f30cba3fcc19d809d01de03ec78f830f03ae3ddc7c7859f028a04e413581bd1282248c1298932837b110431c861704da06f408f8607046a330405f8702837b285c5098a15017e06f2136c69d046a272a135c0ed134a275450c825384f60a4209ccf130cba0c3c7218f1f1fe6365419d8f8f01f611040a2859f013a09b426381390612090c12986af0d6e09ac4bc4139927224d409c892084db197418784410c72185c7218f1f0b3e13b46ca833b1eee027405e823513c20c2413a824304a61abc35b826b14ed08d608f8607183508260768ae6836b06d40fb81bb157906d60d6820912ce289c71081b484133884721809d03ee1dec32d8f1f041225744a189370666257a104c59f0c4208d450e8a21143e10042678208846b2a6411a89e906662a7a11ac4cf03f708d455141f781da2ada0daca9b155a133c11a8aa4835b06b40da831515f6045c32f8e64836b06d455e41e389fa17f451541b581da06b40da8abb03770a5c72741b581da152c55b41ad835a06d418a8afa836b06ec32381b50359078656b81bd8802133c1048afd07fa18f20dac315050e032c2ce8f1f1c863c4c1878f69062a0f9471086d11e420cd40fb8171082a) (q (ReplayFast.packedGroup 6 0x198c1908505013604ec0e484e70806126c0e841c981da02bc09782850cc60c84282809b0276191c034834f0436099c7f081c884cf04dc3088c22843702bc09782850cc60c84282809b027601a40b9816d04ce3acc01e835b02663b3c03d821a84cf03b40b6834f0bfa198c3238267026601fc03d831b1fc2095c6e28db306f636ec7ad831f1c95099e076834f0bfa405c2a68fe11ae6068618f81b6827701a40978285093e0204041845304ce1ac40998ebb1dba231c04b8428826703b407985fd069e344c07dc1850356070a04dc12f050a026c08384cc813701a40578663064203b41a785fd0cc60c7c09980cb01360902057c069025e0a142768f131c8638840d0813b02ea059c07d80af1ed103ee789813b02ce05d47108e4301f604bc1428651052213a40558f2104e20c642838e8700ce0f1a148c069025e0a4414241b5818a390a09dc0ed1e2603ec03480451c8604bc1428271063a0c6474381b71fc240bc055805b027506860978285093e3c4c07d8e2100d2390c0da817103420dac0558291a05e3a1c13841b59c863c4c07d8f3100d20114097828504ce0254743829102ca020c07981b501da258c0e187748523390c7988f1301f6099c04b849f1c4213b40c0842d034306841db41f381e607dc0f98cf703560612139cf1f1ed213b4034812f050a0f9c46380af9e420dbc0578e6508ea3e3c72a425981da276450482dd1405095e076822384462a3a129cd9d16ce0e2c6cb423587be1162111c9f3149a2b2c1ab8a6e843738ac0554213825e0a1415582e7063e06dc29b8d9d192a365c6668d43042605320f9c0ed1ef90656076819483a310f412a8360839303b418f81b7156e2bd40e88ae681ff03b4034812f050a0c7c07f8ebb069e04ca0cac5fd069e372a07fc5050bfa139c08388c701fe0fe4214864507760652062c505018a07220f1cf210bfe17841b8847483bb16341d083ad08ea231c7ef860d0bfd070e07689eb200629220dbc0ed1ef5061607683ce8277090467b8b591ae2087c185413381e626546b940f381da0b5204dc0ed008a17f4331834f013635cc18d8fe0813703b44cf809b027a3de204dc0ed1a8101be0768ac880d3008c1888023025e0a14034849d09fe1384330851680d304ec099809b030a03cc0118103025e0a14189830f00d216f40ee8259014a11ec336807d019601ba099c3150045026e0c28023020604bc1428313089a026c33640f38046040c09782850626061407980fb026602b4097828509760ffa0c6c13502e601840c884b908f106160978285093e04ee05683fe8267007c04dc0cb013503ce0818191031a13e4228406d937226ca011c12f050a03cc24e84ff09c2070c71080ad0206145c0c881350c8e03bc011806d00ce016c7fb8475058e0ae418f83c70a3a15cc09d8fab068e196c0db406d804603cc097828509fe138424e8517038604d418f85d103e60c5c137806d078d008e07984e1032203bc097828509fe127428b8647015a38840e1818507fa176430580230266019c02d8ff7068e0b1c0dbca71149e2b341808ac4826704bc14280f30386388405684e1032213fc24e8517030a0ff438a85d90c16008c7438322804704d424e8319019604cc0b882e7036e008c2b682230655074626882e08267032c2fe81330ada07440f0c4fd0356113a0e8c1d118d63d0c62a41d198e236744938cde836f17f427e852f03a106163bd80f383c603b471080ad01e60d3c2fe81850a620c840f081bd036e06ea0f0c0ed06363f845118963017a032c62582f307fe020c0e8c253188106160768e2101e617f41a780ad025e0a140fb81d10cc606ac0c28e871fce36a406f80e118222eb402d81e683a30c840da40f389da03cc323871a81e7390c0528e21095e04bc14280ad03ee0f040ea80f303560612079c0ed097a3c4c07d8e4303ce02b471080f309f613b418c85071d0e3f847ec85e300ce019402d8475097617fc0ba81f90aba074410d41d581da0c8413641ad81da152209ec27902790616076894712de07544c6412f825e0c440c2418781da2a0a0c2c12f063a03b40c28e7b04d906160978311025e0c740a28291149505160978311030e09cc09782c9056a0ff40a2831d0309066e55e8aa313da2a6427e82ca830b0614186864b03590616535848b12ca2afc5518a91023e13dc05f83650d26066c2598256828b09cc0c3864705920ad41fe812f08820c747108f131c863da478f8e65086a1dec0c280ef01f602742f4859f1f1e02540a2823503c206ac4ac898112f225ac326829483c3264457081e115d508d6220861714d6259455f8aa3017e08d2186c1ab13210b2618f812e83c302fc0f04187861a09cc097831f056a0cc40d582c9063a110433a87810ee632dc0c342c9863e0ee4164831d131d0b2618e877b12b20b2449e43b9863a26421abc27d048d0cc615a812f06620c744b24331825e0c7c55f8a6b0da61e1c34a8631201d0cae0d5892c84e709cc186c311025d0c2e07689c284a31b7478d8250859309f4164430581da24ec4b786a112ed091e185833105c212c412342ff84fa0c146f642b781da281a15ac317025d0a5e5a18f87184909ce09781e3863a09c20e4c4ed1ed23c7c79083d9039106ee0768988825f04bc0dd8e7b142206ec73d812f03c60c4c18a895114be295418783d5148d) (ReplayFast.packedGroup 6 0xd4e27686330dd2393c01f80191fd6116c097851709fe0a1205ec277167e2c8c05e818485fb045c15a81a10b0e06f2170c55f02ba056459a41ad835a0954061862c85ab0b1c0fb835305c20bf416a81ab01fe03ec35681bb025e04143b782851d0e04c4766817886a73a8c12381f706a601b41abc1b3020d0d4e16382a1069f0c6448042a1825e041437c8f01050a0a847bf81371ea60b140bc849f202d0cc680f8eca86570eb401e835e82b7056c1654323870a1244372430d86260532076c0ed07910c16076834e860303b434f42ff81da26a217ec0ed1fc10b860768f6c85bb03b47b742d581da3e0a165c0ed1df50b260768946857303b443442b581da2b4a14ac0ed091d0a460768492850303b424a427381da2a12136c0ed1471099e07688ce84b303b44b7425781da255a12ac0ed129d094e07689d8848f03b445f422381da24ea10dc0ed13f9084e07689f883f303b44d241f381da266a0f1c0ed1255077e07688ea83bb03b448641db81da23ca0eac0ed1389074e07688e083a303b44dd41c381da24420dbc0ed137906d607688b6835b03b452941a181da2b720cdc0951fc505d63a98f4a829b138471880ae827710743674139803a04e407f410981da3fba07fc0ed123206cc55b40fb81da04e400e80ff1202053409d80fb0632185c7df81cf0b62198c2988dab01b231f207dc0fb05da04220a6c139003a04f61908900827703b448d81b3157504e600e8133862604b60769000820f03b448c40ff83a600744808e8701f7073c7c48e36803b007403440f3825e0a147bb8e86815f01a4097828500da138405782811d0d02be03684e1025e0a1424e80f301f60fec0578403087a0d82057c06d025e0a1424e84ff09c2145c1fd809b0c8e01a405740f380da0fec04d806d025e0a1424e84ff09c2145c323806901f604f4057c0f3015d03ee1fe806c81e706ac4c7897112f21a8449e40af83be066a04dc12f050a01b427f849d0b7101b6034812f050a01b405780f3013603fc298810701da03ec18c8fe1025a0652083cebb118e16241d68c310b4607ca07dc0ed03b617f41a78d37020e08dc07d410781da17f41a781951fc236a418b81b681ff03b404d806d015e03cc034812f050a0c6c07f831f1fc204b40db81f3020d04b611b82f281e704bc1428f131c8607e4710817302ca03cc7b481b503ba09ca079c1f90ca2174c81981dd03c502be0768069025e0a1405780f3013604f42fe834f025a0c84099412d81da17f41a7812d026714c4109412d81da0d3c2fe831f036e2d9c06a8a2a820f0d3c2fe8d7281e701b40978285093e03cc083818302f604dc2c982f281e704b4057806901e60c8418e8531036e06b2079c0ed015e0d3c2fe812d00da01a407f8531175a164c079862b136634dc10b81c304b2071c09c40ff80da0c6c2c982f301fd04b60978285093e02bc03680690cc6164c190831b0c560bcc0c18107026502be036809b0baa3c7a04dc5d900db3884076809b027605c40bb806d058e02bc03485fd069e04b40ea85311c3238540fb814d13e629345658ac304fa0b720a6c3851bde08d401e8eb8825b026c09d817102ee05ac16380af00d204bc3238663064204b417981ff04560684076834f0bfa365c64a8d9d199a350c0fb814d027206ac12c8247131504ee036812f050a04ec09ec1071d763b7424d88c7043611c209dc0ed027601b404d82c7015e01a42fe834f027a14c45d68e1902ea0c6406d8c11046a37bc1c4822282eb38645d682c703a21cfc17383891366087c264413d81da02bc1a785fd00da01a4190831f036e04f4129873e827b01a4057809b064205d4795831f027907465d68e1904ae0e2406d8def046a304209dc06d015e04bc142866302763aec76e88c704aa11c209dc0ed025e0a14057864700da026c16380690bfa0d3c096825703a2094c1ff821b01de04ec13e89d913be28241808a0284370bf40bd8ecf014e11ea0e8c069015e026c1638663064205d479580ed0c8e07dc0d5893b13160bfc4b7412d8636198a036ce2101da01b404d80af00d204bc14285fd069e0744041812d05e63d04298831901f634da0e8c0af00da074429880ed069e17f4109cbad01c206b20e8c0af00d20c8418f83f9027b03b41a785fd019607240dd813d0379072607689eb15722a5c35a8a2280db026c0578069025e0a143318505025a01b475d8edd118e0fe41a98429012e02ca096c49f02d605c404182f30c2211440c8406d815e198c0978285093e026c163806d039204d4096816703a202ac76741d180d202bc3238663064207440d580ed060a262a0e8c0ed13d63f0c55c41c981da04bc14283210c8e127c0bd80ef027604e40d5898b12fe0c044ab413b81da29245548ab9060229a2036c0ed015e0d3c2fe812f050a0c8404d8069026e0b9c18f82130cd206dc29b806c813703b4057812f050a026c09d81c903e6074413841f389ce041c2018edd093610f41b0845302fa04d405541c98276026c057808301e607241908e210a6206520e4c12f050a127c034813b01061ac40f9413b81da026c057812f050a04ec24d81c903a30c8418c85311fc206520e4c0ed069e17f40e48531032a2eb47f080d5062e032c63d41c981da0d3c2fe831b1fc22de418f80d50196312a09dc0ed025e0a140c0813104d9026e057812f050a))) (q (ReplayFast.packedGroup 6 0xebc1b28cf90442107606d8bc48837391c1c341ed819a07b20a5c14b190110667828b3f011e105606a8c2088130d1c0378cff064633e2203cc81001a32e21e4c32507920534202c1b901d910060d481ba87eb06a41a243f387fa01da1b7c4e1025e1dac142432782660ff40dbc1b705d605c409986e902d60c4c0bb86611c720fec0ba83ef158e0dbc193831107e60fd419f843917610dbe56383fb02ea0c4c71c836f01e10fce712856d02f10dbe1fd836f0ab2097a1b7ce2506de03640bc43f188a21daa1f7c76b07db12e422886a500690fa628086550a2d0eee1dd88c487cb068c4b243a183460e821eac1b305b10f3e652818917e90f3616c83c9835623221dfc8ff035623321ddc1ab11b90e7e828839e8773136c82c43ad9a4a347c1a58d1886df2f645df844517ad06de1b79051036e0dbc1cf43a992be06cc46543a1836625821cfc8d1036625921c5cd7b1b120d2c6c843779af20de46bb436f829a04ca0fac1b311e106de0b58133197606dc1fe8f86836f05ac099831d1f7632ea099c13306de07da099c30b014a07d417580a51e8206dc09982eb02e2388478985fd060a34120dbc2eb036d0dbe0b8817706ae0ce6192833d067204bc718876f03e212e425b80f901fa0dba148c37705210e261bb8f14870f0ddc73c428186ee0a021b4c37706d101be1c3806e870b0e240374383870a01ba03bc07700dd0e06242806e86ff11fc037437d870601ba1bdc38100dd0de61bf806e86cb0df4037436186f601ba1a5c37900dd0d1e1c5806e868b031475041298ace04a2135c39704d50b461d482d083a311640e84339864a02ba195c55106550cde570864b15bd0c8e2a8851a86133b5c20185a885ff0e3431a80f085b325740d188fa80a7014c2228443199d0b4607684a11ce10b3e6648053088e3632166c4ff064501d603a806e85930fec076426d87e601ba0cace6101f30adc15a82c9032a0a8402082eb1c7e16841758213025e03c4356809d020a1be439d8ded0ef20c44383826d01f212d4202806e859306541388213025e03c43568e87063a17ba0cac13301fd04f609e819485073c8472a426789be084a12cce5d069a095e1e88fbc84ab34fc037424d86ca01ba0fac27b056d005e00b81f51792092c5fe41f58492093469041df877e06cc0ef41f383e607d416788ae83e707cc44d4223868e01ba109c6230082084c18c830f1d2d07a61a5806e83c302641a241b7814a06da0ecc245036f06dc18541b18b7a3c2a037c1b100de2a420d8c3130e7d01be0378325037206cc459814d120d069e1b685290a4e06120c6cd7915660cdc4e78d92830b395c00880130ff905e65d98baf088a2ed2011ce7b004501b617782ed00d905161ae8ce706b504a679182110e9d040e15b80a5814a04ca05fc9b9061502960818e2100d204bc78081050d5a0bac14280a501fa11ec00f842102f23dfc0c640bd8252028e05f81a90146051445d40a3814617ac05e88c0828b028c57483050cc20c4c2278145083613fc24e81e9030905160a281858346245205ec3050cc2028c2f580bd123a068c094c313089d02f627081450ed62bc2051c0bd11ea04a427e81850146068c2274129817a06cc47a40bd860a138405e864714ba04a427e81850ed604bc20d4129864a02bc0944185914a295c18283fb07fa294452781b1069601d447a86e91c9e0c4c188860b060e16947d0844f0b222c9205ec0bd03c2028c27e81298372229205fc1ab09f902f652a83050626113c05f8661062228440658c4504ee0d840d486d11149028e18980a3015e23d2051c1b309f9026e24e817a809306e412340459d4603b2020c0a3048e069c04d8255008a0c9c0d3809b04aa084c022806900820b7418e89008083026c0d382550426011403484d90b6204a412d82ff0b620124020851909ca04541798c911ad635cc20c8208808b084c1688213017a011447683130346088a05ec213008a077405a865d03b202f413d8bc50626061205ec21305a201140e983130179011632e8311008a0cd2109cf010266084a12ac1a71b2a0b446ca82128487090c0fb41d783ae06ea04dc1a7013609547f9890084ab3fcc16c4109837a09d415b409b834e0c4c0848287013603fa121c279037904267f9810904273c0407f410981360422051c0a31d4507762fd81dd0425028e1cf81a703520ce40a383a1062236540d883130446099c12a825704b20b24121827501460c2478f8f691e260a0c166859f0bd203bc6d0433983620ce21d0c33b0da90ce6189833904cd0e7e32e81a686df135c0f342a185c60a821b0c361138d0dae63f814f16690d864df85eb13550cf635680ae83bb028c04f81dc86671c7c24080471c5100862c7802086471bc428b42d99e0202ba169c4130645028654a80a111fd0b4603680fe832b14c4331819484d714540a185c083f30e7c56341f383e626d20fac2d905a629aa0f9c2d905a226ba0f1c5010845024e049840883bf1bf42458ab483ab119425f84c283a3344429641c78362041a0c2c1850346077c0e381da836f0adc0e38168835b06a4062c313037502f60d181e2808b365432e804506a6388419e4045867a13b432e86350b3e36540228313025e0b9472182851e2640bc04e8f8f018a03bc0b881f5017a07540fc81d103e60ccc0db40bd882a06b413580d50179) (q (ReplayFast.packedGroup 6 0x33e41cd8cfb0aca021c16d81ff0a7233940ad8c810072021437b814719720a4402b8168810f01b40178cfd009633dc3a5872702c20a4202cc02f19fa11042228086809701b4045815501da012c0ff822b19ca01b41cd8cfb00b20ecc67f83a719f214fc2b2802f19fa15fc1b38745190203344568ee706d20aac08d8441010f2c8465c404b80da022c1cd8cfb010e012c1d98cff074e33e429f85650b09012e03683b319fe0e6c67d8565074e33e40178cfd0e8e1d1472388ad0dca0da4640804b0e55021e036808b005e33f422084450266021a0aac3f900d904ce0178cfd088611140ac8d06810f3f4c65c406d805e33f40368cfb06f20d2c67f8cf91e320fec043823702660232043c02f19fa01b467d837919fe173c68185d91a120d2c67c8f1907f600f476a8ce50656138c1e88f3b19ee021c683818f05fe05547de82ad08d632e20c7c02f19fa01b467d837919fe0d2c67c8f1907f608845e28f3b04ba0e0412681b5043604bc04f81c282ab00bc67e806d19f60de467f834b19f200f479d832b1e32138c2a88ed519ca17641fd85cf1a12340c67b80871a0e15cc20683d105fe3ef42358cb902aa0a5439180cd1dce07fc2ca40878c06110c31d82af05fe11d4322805d0b8609cc2cc8086812713fc7de406d80da01840178cfd158e1a8c352837119fe14741c1809319f211cc23b406d86e201840178cfd0aea160467f8ce50706024c67c8cb9007a3cec680853b025233dc043808905de01b407f4093805e33f41c18cf9007a160c03086a90b02021c0498088817f14741b8409382d608ea045c083064d015671e89b8804f00bc67e837b011633e41d283fd00e233fc02a805119fe00bc67e818f088a32e4220809300e2051c0b38c81004e02fc0ff823d00f2396c33e8d050e9a1cca05fc071058602fa0c7c08b19f201440a3802f19fa0e940c741c18e4e0a420c7ccff0aca0a440b4cf2906d1024e0a3802f012633f2045c3fd0115045e2088eed0dd61c9c140408b805601440a3808b0dce1bbc33f811700f1056615f8cb8822f00bc1b1807106920edc67e88ad1dea341c2b981ff00a2173c2ea8d031a0215a42a1859706d211042228cb9058633940e0820f0aa633dc2ee8e6a81270c04683408b805e0d8c0388349076e33f47768d050a9e00ac0a385d51a02150c1c4840d0602341c2f08751042617fa017c15919fe00bc1d8839707462cfc67d8cf90aca014429f808b0126051c08b839c829714fc2b541178cfa1d342bf409382b233fc01783b1167e0e8c67c839719f601440458093005614fc1ce80ed0cf20f0c20d4093805e0ec4048cb3f01b603540ab814f178a101c610408b8122022c6834091805e0ec459f815919fe089467b89b903fe3bbc20a408b805e0ec459f807302b233fc1128cf7074633e4015853f072e33ec02885650b0a1d1c3a28e47115a0e1c1b483c3089603b40b78cb880ab33dc1208225061500be02a83fb011633e402a83dd07be09745e283db005e056467f809119f60df459f817702e639f467b8c81031e34141548253051a076a048c055011633e41ed83d105be02441a183908123022c67c805507a20f6c16f837302b2024411e89b907be32045e2818f0312074a048c08b19f201541e883db05be0dcc0ac803d00c23d6a045c02f02b233fc1c28361167e33ec0b681771cce32e467b8d070562414c2d7818680ab00bc02a808b167e05dc0ac8cff012233e41b08cfb1cce33dc65c8d070562024c08b8515093a342419a8373065a0b142ab411782b233fc0458b3f012233e41b08cfb1cce00bc02a817719ee32e468382b10126039e10481e90569024e250849b030e0dcc1624091805e022c59f8173190205dc67b8e7d0aee34147ca84a102d1022e02a8cb9005e056467f807106fa0e140268cfb19f20a2c2178c811a0a009c073853d011616ec11a834106b60d6424e845d178a3404003851d1a0e39fc3e185630bbe340c61082b90b2e024a045c02f02b2128424d8373137208f41854055805e056467f816d167e0df48278cfa805f056467f802f167e0df467d83af005e056467f8b3f070a33e402a83df083901560ac8cff005e2cfc1c28cf901da0a2c0a5402f82b233fc1638cf7005e339404583b519f100be0ac8cff012200bc65c845f19f60d843338cf8805f00bc67c805509560fec2bb4055805e33e40488497086232040a48246805f0154048815919fe159c1b0853f19f6399c03086b31a0e3e8468182b3178a00bc0fc840d092e107c0c3842306360f0c08b835103421b9c2df81ec88470ad41e285d71a01107e6818d071a12191420f41f99a06341c25585151a12170431d8aeb07f607a456b409182b233fc0fc8cfb06c233e401e8423012232e2211c15919fe07e467d836119f20b1c67b84a91e1e129c2868c810f1e05240764421802a0acc3b443afa09e32e2163c2c702b20eba1dac3611db633ea1d7ccff011a08ec02f8edb010e33ec01e836119f105662118421075e2cfc1da83fb1d8203b467b815102b232e42e18c808847108428a8d09075e2cfc1da841919f605dc250849d19ee0cd4195832d19f207c41268a9f03d20fec5494421875e2cfc7608cf70bb20cd416a41b58b9e340c0da83eb1d420c442e28c20883f18ec08b4169851a05a2129ccf719023414154828d013e094a1d7c41919f6) (ReplayFast.packedGroup 6 0xcc026c319061a0c74025c321005d00ce24e8e44805f185c07080d901be077c58e8b31012a0fec7dd80b08053140c24e81311d0e3eec7f3802905da00ac08a817b034a3a0a015c4db08061dfc0f084c280533a1c098849d0a063fdc3f78181003e015c04180991c6e0fb41068436804f0c7401380a50485009e18e8108804300840fb4025980e0d2c5fb402184f209fc0d9802107760c7446b4021829a0b7418e89b2802f07a45494003861609fc13d810303ed00060018d5d000617540008017004215d472a8007205a2d6c76d808f169a2c8c2e78b6504de09a40de8a3b07f607a451640218aea3954003902d1db603dc220808f00de331c61a8d3b0042054c10280250a3e153c6c080b91926009c0678bd4804f15d472a80070022009c23083e1031602c2013c3d30781009669d8c351e16173c1378d7f019e09a45ea81bd11460fec17782ed015e1d4a010c0291afa331c69d8d830a8a0814159856f002a1a9c355869b0e5e073414d8609050e36042ee8ee8802f000c76d80f7011e1754012806f00421a3423980270442331c61a8d3b002e360a013c473081a110412e8027056e033c5a9402790522f3c5f18bbf002a054c03686aa8043000c2ea80250aea395400380111db603dc0008467004e01bc014840d088235f46638d3b0a8a054c010820501da0a5446387250d36072c34880b717a900962ba8edb01ee023c0128467004e00840cf80f7166e023c59185751caa004476d802b08c2136c0cc81ba80572c8c2cd826f0ad900862018f731f7a3b2c2f083bd0041009e12b8032804b2d3459b8b230d1a2da42398017856606840dd818701860c5c0de40038baa000c1bd834b16b608840008b6304ba0dec1a58b5b04422c3412785cf16ca0adc1108b0d0aa217641fd835d13fe3894004800707d6089c0638b2280072d740378d7704422f5c2ea825d002e0adc1fd83230eb63892000c04b167e00bc67e80251972054c0018cf7009e33fc120822500020aac1568ce51e06009a000c04b167e000c67b804f19fe08940178cfd068e009465c804d02a6000403c86770cf603343938f230522339422084451c9a33ea000c04b167e013c67f802f19fa0d1c0128cb9009a054c000802b19f20154222808480ab049c148404f80962cfc0128cb9005e33f40a9804f1a0e0c0420c8cfa809f012c59f802f19fa01640ff805500962cfc0018cf700b2083c67281ff009e0b04781404f805e33f40258b3f004a32e40a9804e80b300bc67e804b167e009465c815300b2021c013ccfb004e226a043c059073200bc67e804b00aa2cfa02cc00300962cfc0178cfd0472021c640808b00b21022027c04f19f5021e025800304722cfc0128cb9005e33f40a980ef02fe03b4043805980962cfc0178cfd06f601bc67d8cf907b60f4423083728007012c59f802f19fa016467d8003068e01bc67f8cf90442023c5e280cf184101560378cf900b23bcc67d400380b233ec1cc804b167e000c640805919f6009465c802f19fa054c67f82cb071e33e2001c05919f6012c59f8025197200bc67e8153012233fc1a3838f19f200ac29f8117057a3414672829d00aa341c78e8749052207fc39287231e06391c34482ab070e000c1e180ed05ca02bc8284055812233fc0178cfd00962cfc0128cb902a6016467d8347071e33e415e8ce5022e341402680551cb60e7422081c10cf501560ff80548123016467d802f19fa012c59f80251972054c045806f081233e42a88393008e0f44682812106be3394206842b08ce341c78e85df0ade0acc14a82fb0c11022e02c839919f501660258b3f004a32e40178cfd02a60dec027c027011500960258b3f005e33f40278163004a33da027c04b167e016467d8027005e33f40278cf900de022e076808787ee091a012c04b167e016467d8051005e33f40278cf900de009467f8e6f19ca15c404583690dea021c0e0408b80962cfc02c8cfb004e013c67c802519fe00bc67e84410886341c2b98e6d1a0a3bb43758761026604fc30c85dd0bda0a1c189900a80b300bc67e804b167e013c67c806f004a0e6467f404f804a33fc0258b3f005e33f402c804e80db1c9c14a4059804a0e9467f404f86f603dc67d402580962cfc0178cfd0b0600940ff89b9044a0b0c0438cf71a0e3c341808cfa804b01b402c808b0e9a0094027408b80da022c0258b3f005e33f41a380590afe14ec1ee8d008117012c59f802f19fa0d1c2b28084804b012c59f802507be2f12027c7290cfa012c59f802f19fa0d1c0278ce5010e0a4403c84411c9a014467d408780960242027c04b167e00bc67e8347009e057c03c406d80b20f0c0258b3f005e33f41a38cf9010e022c015853f05b639041c3405980962cfc0178cfd068e160c0368cf9076e021c045836719020164672815f057901660258b3f005e33f42c1805919ee09040b18f0301da04dc726405980962cfc017805919f9022e0258b3f005e33f41a3858303fe26e4112861d19ed021e2c1804b005e2cfc67e8347076e158c1ba8d0680db012c59f802f19fa0d1c0368085871e33ea02cc16700b101b60258b3f005e33f4013805982be03b202bc09501923a2a025c06d005e33f41d9839b074e33fc67d8cf9009633dc0ad8c8100ae110c22280591a0e32e475886f680af00bc67e806d076633fc0258cf7074e)))) (q (q (ReplayFast.packedGroup 6 0x6e418989b480670c4c019413d86260be209cc5ad0dee067a09acd851b1e0d2c6cd41339afa362c1a58d92824b2c8c61a8365186d04860928120825f04bc1bd806f1bb104be5c9834b171104960928b8706962e42093c3651bf104961bd806f1ba904866f08df706ca2e6a08fcd6b1ada0d2c6b7411b8ade177c21040c38186361a08cc4610d2d0006000818d17b1045e28d842b01f7147407d80111ca9045608a811706f20df45cb4117971e0d1c6f941159742380c1bd8dfa821304145cb8b8507062e82082c1051bba0d1c6f34105870a01bc701410382062e3c5cb834b1709040e0818ddd06f63742081c06f06ca37ca07ecfc50552407c2ca40fb8a3e0d541e040f986d6055c0a48b3a81cf039c24e813705c60fb40c040e781ce041c0d180f881df12dc25c80ee81cf13ac27384e104ce0c3c15084890956409c18d80e70cc614c46f240f9863206ea077ce9908dd03361648246818316fc06081250e1e09b2064cbf506963002061cb5f06ca35e205dc37b06962d6a05bc38b06ee0d841c18d8681630ffc028c0b700a202c41fe83f9018602ec0d080c9061e0102064c103056a076412840c3814a02ee1fa80ec814b02940ca40b787fa0fe405b81f7037203b402a80af093e041419c40b787fa07dc1fe835680a30ff402880c3016e188c1a78040816f030c02880bb07fa0fe405b8357039102de05d83f907fa030c0ee80b500a2164c0ff80b104c22f6c480829317ca17442eb866317be2f7431c80b68187014405d83fd07f2011407c80ae80a30c3c1fe83f90626014420080ec80a30144188859307f2020c17782bb00aa38841208e4b093e105a028c3110176164c0ff80b107fa0fe405a81dd17b6030c076808305de0aec07c8b0d0482392c7598bd717aa01440a5839c81870ff40e340bb87fa02ec1fc80a5035a03b205dc3fd07f201141fe8138816f158429d8f091cbe15fa058c3f907fa0084076840107fa065c0108344814f3b1c7e740a38146113a04cc483136a09ec4f64095812a0264223844b18b5026660c8c16812b318463684451835024618e89948117037c5874087934e09fc13b8a24804b00840368024810b2c44589834b162901e603c8c4f18b60d84632407980f231341c18c5c80f30d2c1bc8c5080db008400180e101b2037c02c806d00f2021404c8087014e060c81e82eb012a024404540a7864e00dc7c2408796120c9c3af4079803601e4043409987fa0082043c08700da016401083fd01be0364070802100063874584903d01161d7c175809587f617542d580b481172cac1bc8383164e2c943308e7f07ce176a043c06d0042004c0038085010e398408a408780da037c06c80e10042021c03080911611021e001802109b6078c036805901be0364070808b0c2e021c04a805d207a2c9c2218b30812b05e4048c3fb0ea5022e09a8fb6810f03c417f838d066a0c44193833f161216dc3a94085803601e618880ca80db0084330836e80b3394c010404f809e2fcc1b08bf8809f0de41c18bf08043016401040038036000c251849f00aa04b2001c003009e016618880a50211013e24e804f00ab04bc142404f800614ac06f80d901c2000c24e84a10036015402783fb00b22c24804872106b62c4c1b08b1080b308d43a984ad1cae2c941b08b2680ab1d7c175816f1ca6127428883fb0baa357417f83150f4e16ac05a8b0b1626112c58e404f9656015458b400380060084250849d0036053402680df01b2038402c8b09046a0fec59281e9009d01660f8814d004e1c841268b1300ab0fec256402180360084480801d803a012e057876f01f1008601280208007000c012c14d003f006c1cf40038006006c012801f03e204bc480401f80fe01ec00d849b05aa015402580fd01f6007c48080f9014e0cf202ac17300363c4c480404b815e05dc09e4025804a12740f8814d00360154829804a80ab0934013404f87aa0f2416c404d87420efa025c0d90a2a318c19783e51205009e1d481ab034623f2012c01b02da05dc03d84a1093a0534065831f1cae3a2c18b83fb0aee185c0f880df03be2fbc5fb8bc317fe0ca42ab824d023e257a00dc31d004e0c3418c802b0036128c250849d06420eac0bb861719760c4c05d805b03e2077c06f8e9d17de0ca41fd8e570aee01345fb8017849a005c54f401b8626006c015803301062b1c19080df01b200ac01980830036009c1fd8319061a012c3e3832b0c2e077c02680250336315c1a58c6c8097037c06c802b0066020c00d802707f60c64186804b0c2e077c026804f06f20d2c6f4404f9c0e0d846f1404d97fe066c630404b809600ac019808300fe009c28185b9003603c41fd8319061a0c743b2835b06ba3974634851d035e191c61e81df02d600143e9825b049604644f289e70b0e2732025c279004e0c3418e81f480670c742aa831d144a09dc18e89a68037009c015831d1d0e3eec02d801b004e00ac098831d061a0c4c190808300520fbc08c864711ca06cc2fb402f85da0c9a015c0270a060c3418e8033009600bc176804d02623a1c0bd8fbb1fce00ac08a404d809600bc0138e530099012e0138319061a0c7424e804a805f00cc0138319061a0c741fd804f0caa19844ca82f3005e04c47438b3d1f763d22027c02706320c3418e83fd20b612e4131804b8626012a019c0270ebe) (q (ReplayFast.packedGroup 6 0xb2c67740fd830a072468c80fd1a3507261c184131a620abc47b41859a4a34ac07ec211055e236a07ac327007205fc01b815f010202bc01d80e5014a05740a980f5045e072407e8d1d190a104c4c08091009903f61938081006e00e40bf80fd1776034471c8c1281fb0a240ae8153064e03940528081006e00ec01c80af02fe03d411781c9030a03f40c48bf90826072e0d18980830b080c10a8d3c81fb0c9c01c817f006e057c01d808102ba054c1dd88d9030a03f20e4c15f19462fc468a8d4f03120a2410188f907762364157818505521d446eb40f5864e00e40bf803702be020401d80e502a611040a380f5009e072c0e483830312345410e81e5064a0eea0e5cca91a3a062410e83bb0122231207acdcf1be20eb46558bfb0512104c07a86850e4a0a520b9cdad1b6e36e41698c9a81130144044412b8a6a335a052c15d02a6052c20185b5087a0694052808881cb05740a980e50b6a3d12072c173065605740eb803d064e01c40728d1f1a1a0e9c05781cb1f0e022414b847b0256017c65e8ceb03b3066410881d881cb03941d381d7064e00f47c38c47046a03445f440e5865605740eb803d01ca0e9c05781cb1f0e022423d812b18ba017c66c81991aae080c0ecc2ad124903960a9803d064e076410e81d7007a05941d38f45046a02bc7c3805f03b603945e880d11859076e60b80d1178107661d38f8483af00f403083950111074e23a857302ba05041e341cb8012004404441c983920d2c1c18caa839332941bc8ca2808b011410b820116a9071e098839e8387100c0d2412997aa2f6c5e98bcf17c22efc2a381288357057421440b1835e100c0b281aa803b02c400e41c18a1e0072056c0ad0039014e029801c80b7016c00e404980920072039c073003906f6793801c8137026c00e41bb86de00720dcc3ef003906d6729801c835f3edc00e41ad87e2007201ac035003906ae1dc801c834b3b7c00e409381260072014c029003905360a6801c83430b4400e419f859a00720a2c1450039066e199801c832f09ac00e41958ed600720c7c60b00390636151801c831716e400e41878b8200720c2c6530039060e3e3801c82ff1fbc00e417b8dc600720bcc227003905de374801c82e7413400e416f9e8e00720b6ce17003905a6727801c82cf1aec00e4163997600720b0c75f0039057e3ad801c82bb13fc00e415b8a1a00720acc49700390556250801c82a7127400e414b89b600720a4c65b0039050632a801c827f140c00e413d8cc2007209cc3fb003904de28b801c825b145400e41258a220072083c4e10039040626f801c81ff137400e40f381e635e41c28b5e81e70d1c1c18b5a81d715d476d8ebf04dd031628e835e8187130c21380ea81771dec00e40a7876e088a04ac0c3012a02ec6bb4095818602ec0378b5c808b2d241058cf0803b011400e812c804317f43628fdf09ce2914080806b0866064200ec021014e025400e4021803a010406280210bfa388407f402181e6008407fc1a9048d008600e83130082388401040f386220072053c0a7048d0316062801c81df0d1c6c440a7835a3a8a052c165014d02563b780a48083188c18780411c86197478f83351f5e0cec27686331e26025421983e306a5025632e836f06260c44065830f066a3ebc18a833b09da18cc789829f1c86194c27f8e65050a04fc7c7861701de395c04a40ef85ee185c04a839b07322d1a04ac02301b20252074ce7508ad039e6d38d9d1b2e36043028c9481670f541e640af81e6039c09b84ff093a144c05980ff0b5e3d4c3bf8035007203a426084370a1e02ba059c49d026e060417182e5015e02ca073c0e706321aec7fc827081cf04dc0928107093a0dbc3b583f10136060407780e70c26404472a4125826e02c4083cff900390086182802081ff0b9c19340f3861e0072074c50f1cf602ce18c839e816312741f7409f8bf627d404f8908815b1dec712406980d20fec0488097835203b2048c06907f60244330836f1c4a024404e80690ebe394c19382e505d60fec0cb8051062202b42fa80cb012e01b42e38b23070a30d2056c5d50b550246048809786221642048c0690ebe0b940368e53064e19841b783fb032e014404883110bea032c61a812516462ec41c287531cb230ea048c0690ebe0b940368e53064e19841b783fb016a2c340d183f311c501a60d482470162068c0838d95032e38843b785fd060a0c44010405389b612841f4404b9db6397411140499cf601a2022c313003900ce1268d8c803b03fc1388019003a3a82010c0cb0042075c620401980320112011c053059d00661fd83130032011401184e101e5006602280ad00920064374810d0632393c27080ed062600cc04880730166189c025809708ad02b618c813c81330614294836c803300cc1898099003102ae5b78b7716fa2dec126863b065e2a9a00cc033008a01cc02484e101da0c4c0c98319032215ec7c7801905e205047f68497009501ce270830280b7138405580e90321012e0258d6f02be2d62025c15d02c22d7a024c04900ba1bdc7a7875a809332ec02d8fa6808b07ec019831300960122019c033062601cc056804480e702b41898069063a3c04190853105f900ce0a48033015a0c4c01180ed00e6393c27081910626008c281813906320be40f98b5882930c4c01180ad01da) (ReplayFast.packedGroup 6 0x26c0c0823320220bac176825d132a0002008c1530386042c0a5840308760144057815d00220c242c485e10ae6071430a401182a601440ae804703160042023c1c3035e170c053401182a6070c085814b080610ec362805102ba3954008806b02723ab432c8460808b013c0644043820205242ea8634802b2dbc2258b7a8027010c023815e801f01d40f48712800b003c0028013022a01a400a8045001603b2022c3df008a036c5fe404586fa036c6044015824a056c0a38157008a0a2c21883df07a20054261404599660df4656400b8272054c0aa800a80270014007801301c235f41b28d8a8027003c00280db04422ff41bd8c031dca2ef40ab81390341001609c800f000a045408182211632397478b8b490bb22d8c12e824913f6034c2fd8b2d02f24022002c005027203b40018b62800b004c5d0804516c600140918139045a036401f8b2d04b6186a022c00516ea054459d8b63045a03640068b2c800b004c5d085cf045a04b40098ba1001e2e3c170806716c603e47378b55174609945d4805b03fe01147ed8233023a04e40bb8005030e07ac31d8a4280b704b45d4832f0d7a03641228b2d1d5e186c031805a80cf2d8c07c8007045a0364596819d1d1500c61268058802b011c0c990368027003c2c18069171e159409c8e5d051610bc5b18b49166a2e9410c854100620a3c79a400f801e0d2400a8109025a04940338ba9209e050c026800500de033407c8013032e2e8c31d807d83522642009c1251cfe15e4009800702b20b7c08887bf032501be00a800f06920424096812502b605bc0ca81550a4e04e404c4067a09e0e1409280d501b631bc6048067009a3a2a00ac5d91aba05742ba8ebf0d4606fc0b38015026e065422a8015000e00442618139078239d43a9851f032216540e78306802b041c07f8752801f04e40078015005a379c2ba8ebf00fd00b6299815d0112051400480071caa1afc28e83590852066a00ac00f170a2e842a88575002a3d741ae40158aa23574351800706be0f44049400f8b0601f45c28015172e003c5d28229166a020407f83d100de3b6c0028b55005a11040ae825909861f2c2318741167502062ad82a506ba002400385330d7e06aa007c00f000a119c037857d0d2e022472a8007028901be07f83d10231003e00a8b970b06177c00780ff07a23b6c5aa802d0882057412c84c30f96118c08d8b3a805b0bfc2f984471675003e2c18e5d169207bc2068edb0f96003c59a853302ba022200ac06f08be005414580f9010100560378159069a2d242a0845f16761174002845502ba11042c183d716323b6c0168b550f960054353869b039a0a1c08d8ba51dc20a0a037c06f0a6501f603e80750105022608b866a81070d1c04180890a661c841ef8c67019e300a044c3470106057412c8d27043e02240a5840309860f4407d835d0012001c35f408983de3b6c6ad82351806057422080ff07a2130c2308463000a336c15980150d561a2c77c80cf195e319c02380c51d7d020e037808181da05540a985ba80df04940ad83d100de130c22a8e5706da004c4cb407d8b06041403e80cd0b0604140a9872100ff0354629407da09e01f2034c0691bce2e141be8dd080d301a41c28361171d01f666a814f170901ee078810105fd016619b8aa2806f016401b406f8296056c21240699bf60d945d0406180ae0cbc04a405980b20dec077405996ba0de45b0400b86b20d6c290851f0016102c02c405f82ba052c731405982b60494004868680af04bc6f28127173d01360b180670e420c7420782de806f36445af837d1b0d00d60798d7b1b2201bc5b0402f85de06da014c31d073d007609c801d006a020c03f815306ba0d6c05f80b0803b007401a8083009a1a9409c8153006e06d402f816b046200bc0ae814d00b2020c03d81ff03160e7c18e8e870052015c2fe81471c4a006c0e48bb917b2039c05c8bbe80bf05340bf839e806f06d40b2817100f6053401b831d1d0e07f4014805704760a7c09c8e25003604a202cc08302a6057420181a502ca0f2a026c01d02a600d404180b70036016401b401d806a020c0da85d9029a071c00e4037829a0e7a01ac035006d00ee0b0839e806b0394193815302ba01747fb806100fa017c01a8e87015e12e409b803b03a601e46ab8cd9033236e415689588077160c03c803b009a0e0c66981d91a9d013666b8d55025606641088924807736b41c18db6806f0394052832702a611040a38089010200dc01d8039015e05fc0be80f501a201340348d0b05a6343a068cc9b193232747828383193d01a60af8441009a160c0b98f0300d22f9c6a48189040e238a034c2d317d6034471c8c48809b057c07e846d1b5a36dc209898100d2013207ec0fd1b5a3c146d840fd81fa3c142ec819e81fb057c6df841317da245207ac153064e022401c817d02fe00dc0af8081015e00ec07280a5028e03d4781846d1e0a03f40c281b30346072c0eb820311b6237c15784131c0d075e6ac84131229072e0e58189082630020d9c15f030a068c0af8de9079e354c15788f8834708740f2832503660eea0c2c1a3043a075c1c18ca7030a322a0ebccb1191a06161578184834732d464782af0406061649281a311b503f60af81c901fa320c6448383190d03f60c2818901f907265e58bcd07062f1a0c2cce919da))) (q (ReplayFast.packedGroup 5 0x409c809680073a9c000c051000200440788011000e000c002812502b604b40aa80010272002c0d3825500460022008c00700060014092815b025a05540008055027202ec2f380ad016a2f6c5ea81a706c22f5a002c043000a000400381250baa0bfc6ae812d0006002602a839f06320c8430b81df1b1a00c46d540058272001c2ea8155000201540da80050b5605b400b8331016a389405e8be0800f000400885d500f6004409c80131e2e00247388183000e031c72e85d50442097478c80011aba015406e801b002e389400f824d154609f44ff401f81ae2eca00dc01b01ae30da00dc24d06f6027c586401380020154009801f002f07040364013802600040088d5d012a008c00080550051004e00080111aba176402a8013036a0e7c09f83190642062c30b801b026a01640ef80328027004c012802b036e008c0438001002235742ea85d9027204d4099811f065a009c206837f1af2005c6c340278002357402a8139004e09345eb8d7701420f140c180b2804f000402a802703062a7a015c013000200446ae809501be0212012c0010022357402a813902ea025401580cb01b22c94594834b164d004e00080111aba01c407080948023000400887210be601540b1839f0002004409c8533158e07040368034802300040088013004607c2009c0130022000402a839f004700bc0b0401d92ca09e44a44013802204e400d801300a615dc05b401380360c640008617016e006c18c8011027200f472e835d063a1474011805d02d61e5a008c011005600da008c001002207c40e0806d006d004600080550022004c4bc40118002015400881b5073d0046126800100aa0044496801381224142008c139014e397403b8b43171a086401b4001827200040288011020e064c024818f002639d402f401180a20004008801d06b214741ad8007028204f4057815302ba39540e383c6803b01440a08001015e054c0ae814b005a06bc0bd85bd0bca0752008c1670002014472e81530aee39c4152866b08b234440de801103a2389400e8321054e028a00ecb1b180a0d1c605401180a200041ac851d06b6001c72a8051015e00041ac85bd02a6067a002c2eb02c10006000815300a2001401a8051015e0092002c0010272054c028801d000a04f42eb814d073e3a1c0c6801104be3892008c363008900160a9805103760012000c05102a617640dd8001000b06e4098816b007500060a980510bb2000402b85d5000a06ec00880af02ba062c0ca8061033e12e43a882630242189402381b5062a06c2023d05112cd00060a980510bb206ec2e785d50272004476d808f1cb203dc0758753035a) (q (ReplayFast.packedGroup 4 0x360028177000201440018005000e0c4c006810d007e0c6417a82d701162d62006c00f000201440018005000e0c84189810702720034026831d00e63f9c18c819303ce019400882f502260b5c0ac8b3903e2185c00a4011800600640008051000e073c2ea8f74801b041c0068192801f00040288003000a001c1908313020e04fc09c8163032605dc18c803f001e04b4827801103e2129c7b88617021e109c2cd82f505ae02ac5ac4011820e02a4074400f80060c640bb800100a2001c1898019027205e42ec800900170bd424682990d32029a004c241009608fa003c1770072170c6de8162800b001400081391d2603b2002c3130007000c18880088007001c002801d000604f41878335000a0144000813901da032c005808d05ee1be42468971001e2602005c003000e04f4187816902ee00fc04e833500820c542b6800500a2000409c80ed00ea041c06582e9001600444b8895900fa25e44c789490182135413a813b050a24f42cf815d00423e7a008c2e9007e04e402880011fea08dc11884d30bea096c03c83d902b6030a005c13900a200045998ff5046e134c2fa8c7318c60d8462c40078ada000c0048169013a0c540028051000204e4076807501c61a04385800712f100260028965000204e42024007932225c43678948800b) (ReplayFast.packedGroup 1 0x144000813901da01d4001813900a2000400280190626001c00681790bb200240bb83190015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22370 : (runProg 6 (evenMask 217) (s22370,get4 s22370 0) p22370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h95 h103 h104 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4402,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5486 u103 103),Z990,Z990⟩,⟨(R u45 Z2084 45),Z7016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2998 u124 124),Z7794,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z182,Z4730,Z182,Z182⟩,⟨(R Z1223 u56 56),(R (R Z5695 u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2247,(R Z7203 u88 88),Z2247,Z2247⟩,Z3392⟩,⟨⟨Z492,Z5143,Z492,Z492⟩,⟨(R (R u29 Z1483 29) u31 31),Z6561,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u109 Z2411 109),(R Z7507 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3671⟩,⟨⟨(R Z616 u80 80),(R (R Z5295 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1827,Z6841,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z7649 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4523 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1007,Z5535,Z1007,Z1007⟩,⟨Z2160,(R Z7083 u88 88),Z2160,Z2160⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z262 8),Z4968,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1354 u89 89) u94 94),(R Z5727 u103 103),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2281,Z7243,Z2281,Z2281⟩,Z3495⟩,⟨⟨Z533,Z5193,Z533,Z533⟩,⟨(R u95 (R u93 Z1595 93) 95),Z6735,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u113 Z2508 113),Z7534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨(R u16 Z778 16),(R Z5332 u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1854,Z6869,Z1854,Z1854⟩,⟨Z2754,(R Z7680 u88 88),Z2754,Z2754⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4610 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R (R Z5584 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2189,(R Z7115 u88 88),Z2189,Z2189⟩,(R Z3235 u31 31)⟩,⟨⟨(R u8 Z310 8),(R (R Z5054 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u95 Z1404 95),Z5752,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u109 Z2322 109),Z7318,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3547⟩,⟨⟨Z562,Z5223,Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6795,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7572 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5405 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),Z6923,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2809 u56 56),Z7713,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4684 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5653,Z1148,Z1148⟩,⟨Z2229,Z7143,Z2229,Z2229⟩,(R u120 Z3310 120)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5083,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1440,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2359 109),Z7390,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨(R u16 Z584 16),Z5261,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1763,(R Z6823 u88 88),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z7618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3847⟩,⟨⟨Z936,(R (R Z5451 u60 60) u124 124),Z936,Z936⟩,⟨(R u104 Z1965 104),(R Z6979 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2921 113),Z7751,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4414,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z994,Z5501,Z994,Z994⟩,⟨(R u109 Z2122 109),Z7022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z7822,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z4916,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1321,(R (R Z5706 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2255,Z7209,Z2255,Z2255⟩,Z3422⟩,⟨⟨Z499,(R Z5157 u103 103),Z499,Z499⟩,⟨(R u29 Z1505 29),Z6713,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7511 u88 88),Z2435,Z2435⟩,Z3677⟩,⟨⟨(R u16 Z682 16),(R (R Z5304 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1834,Z6847,Z1834,Z1834⟩,⟨(R Z2651 u56 56),(R Z7654 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4544 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z5541,Z1019,Z1019⟩,⟨Z2170,Z7094,Z2170,Z2170⟩,Z3181⟩,⟨⟨Z290,Z5003,Z290,Z290⟩,⟨(R Z1359 u94 94),Z5733,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2293 u124 124),Z7258,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3501⟩,⟨⟨Z537,Z5202,Z537,Z537⟩,⟨(R u16 Z1623 16),Z6741,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z7548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3730⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5347,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1858,Z6877,Z1858,Z1858⟩,⟨(R u120 Z2762 120),(R Z7686 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4630 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5603,Z1107,Z1107⟩,⟨Z2205,Z7121,Z2205,Z2205⟩,Z3267⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5064,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1414,(R (R Z5780 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z7334 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3568⟩,⟨⟨(R u16 Z566 16),(R (R Z5232 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1712,Z6801,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z7578,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3795⟩,⟨⟨Z904,(R (R Z5416 u60 60) u124 124),Z904,Z904⟩,⟨(R Z1946 u40 40),Z6950,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2820 120),Z7730,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4697 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,⟨Z2233,Z7154,Z2233,Z2233⟩,Z3319⟩,⟨⟨(R u65 Z434 65),Z5096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,(R (R Z5850 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2363 109),Z7491,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633⟩,⟨⟨Z595,Z5267,Z595,Z595⟩,⟨Z1789,(R Z6827 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7630,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3857⟩,⟨⟨Z959,Z5457,Z959,Z959⟩,⟨Z1969,Z6983,Z1969,Z1969⟩,⟨Z2946,Z7757,Z2946,Z2946⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4459 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,(R (R Z5518 u60 60) u124 124),Z998,Z998⟩,⟨Z2150,Z7035,Z2150,Z2150⟩,⟨Z3044,Z7829,Z3044,Z3044⟩⟩,⟨⟨Z194,Z4930,Z194,Z194⟩,⟨Z1328,(R (R Z5714 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2266 u60 60),(R Z7227 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3463⟩,⟨⟨Z507,(R Z5167 u103 103),Z507,Z507⟩,⟨(R u95 (R u93 Z1581 93) 95),Z6721,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u104 Z2472 104),Z7516,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3688⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5311 u60 60) u124 124),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z1846,Z6853,Z1846,Z1846⟩,⟨(R u120 Z2667 120),(R Z7667 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z5561 u103 103),Z1029,Z1029⟩,⟨Z2177,Z7101,Z2177,Z2177⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R Z295 u72 72),Z5011,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5740 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2301 45),Z7276,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3530⟩,⟨⟨Z545,Z5207,Z545,Z545⟩,⟨(R Z1628 u31 31),Z6746,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2517 113),Z7555,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3737⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5362,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u104 Z1862 104),(R Z6889 u88 88),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2775 120),Z7691,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4643 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1118,(R (R Z5622 u60 60) u124 124),Z1118,Z1118⟩,⟨Z2212,Z7131,Z2212,Z2212⟩,(R u120 Z3292 120)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5070 u60 60) u124 124),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1419,Z5800,Z1419,Z1419⟩,⟨(R u45 Z2335 45),(R Z7342 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3581⟩,⟨⟨(R u16 Z571 16),(R (R Z5244 u60 60) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1737,Z6811,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z7590,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3810⟩,⟨⟨Z922,(R Z5423 u103 103),Z922,Z922⟩,⟨(R u104 Z1951 104),Z6962,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z7736,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z4219⟩⟩,⟨⟨⟨Z141,Z4702,Z141,Z141⟩,⟨Z1202,(R (R Z5669 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2237,Z7160,Z2237,Z2237⟩,Z3333⟩,⟨⟨Z472,(R (R Z5112 u60 60) u124 124),Z472,Z472⟩,⟨Z1460,(R (R Z5860 u60 60) u124 124),Z1460,Z1460⟩,⟨(R u45 Z2385 45),Z7496,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3642⟩,⟨⟨Z605,(R (R Z5282 u60 60) u124 124),Z605,Z605⟩,⟨(R Z1814 u103 103),Z6832,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7637 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3873⟩,⟨⟨Z968,Z5463,Z968,Z968⟩,⟨(R Z2001 u40 40),Z6992,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2979,Z7776,Z2979,Z2979⟩,(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4503 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5527,Z1002,Z1002⟩,⟨Z2156,Z7061,Z2156,Z2156⟩,⟨(R Z3049 u124 124),Z7841,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4936,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R (R Z5722 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2270,Z7238,Z2270,Z2270⟩,Z3488⟩,⟨⟨Z518,(R (R Z5184 u60 60) u124 124),Z518,Z518⟩,⟨(R u95 (R u93 Z1591 93) 95),Z6726,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u49 Z2490 49),Z7525,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3712⟩,⟨⟨(R u16 Z729 16),Z5321,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u104 Z1850 104),Z6865,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2713 113),(R Z7671 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4583,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z5567,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2182,(R Z7111 u88 88),Z2182,Z2182⟩,Z3211⟩,⟨⟨(R Z299 u72 72),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u95 Z1393 95),Z5745,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u109 Z2314 109),(R Z7308 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩,⟨⟨Z551,(R Z5214 u103 103),Z551,Z551⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6768,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z7567 u88 88),Z2522,Z2522⟩,Z3759⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z5379 u60 60) u124 124),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u45 Z1873 45),(R Z6905 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,Z7699,Z2785,Z2785⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4664 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R Z5640 u60 60) u124 124),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨Z2220,Z7136,Z2220,Z2220⟩,Z3300⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5075,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1430,Z5816,Z1430,Z1430⟩,⟨(R u45 Z2339 45),Z7364,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3591⟩,⟨⟨(R u16 Z577 16),(R (R Z5255 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1759,(R Z6818 u88 88),Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z7612,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩,⟨⟨Z931,Z5438,Z931,Z931⟩,⟨Z1960,(R Z6975 u88 88),Z1960,Z1960⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7740,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,Z4234⟩⟩,⟨⟨⟨Z165,(R (R Z4724 u60 60) u124 124),Z165,Z165⟩,⟨(R u8 Z1209 8),(R Z5685 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2241,Z7170,Z2241,Z2241⟩,Z3352⟩,⟨⟨Z485,(R (R Z5135 u60 60) u124 124),Z485,Z485⟩,⟨(R Z1464 u124 124),Z5868,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2396 45),(R Z7502 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3651⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1820,Z6836,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R Z7645 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3877⟩,⟨⟨Z985,Z5476,Z985,Z985⟩,⟨(R u120 (R u104 Z2068 104) 120),Z7002,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z2993 u124 124),Z7781,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4410 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z5489,Z991,Z991⟩,⟨(R u109 Z2110 109),Z7017,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z7818,Z2999,Z2999⟩⟩,⟨⟨Z187,Z4904,Z187,Z187⟩,⟨(R u29 Z1255 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2249,Z7205,Z2249,Z2249⟩,Z3395⟩,⟨⟨Z496,(R (R Z5145 u60 60) u124 124),Z496,Z496⟩,⟨(R u29 Z1501 29),Z6681,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R Z7508 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3672⟩,⟨⟨(R Z617 u80 80),(R (R Z5300 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,⟨Z2628,(R Z7650 u88 88),Z2628,Z2628⟩,Z3883⟩⟩,⟨⟨⟨Z35,Z4534,Z35,Z35⟩,⟨Z1008,Z5537,Z1008,Z1008⟩,⟨Z2162,Z7084,Z2162,Z2162⟩,Z3158⟩,⟨⟨(R u8 Z263 8),(R (R Z4976 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2286,Z7248,Z2286,Z2286⟩,Z3496⟩,⟨⟨Z534,Z5194,Z534,Z534⟩,⟨(R u95 Z1604 95),(R Z6736 u88 88),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2509 113),Z7537,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3725⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5334,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u104 Z1855 104),Z6874,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2755 u56 56),(R Z7683 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4611 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2197,(R Z7116 u88 88),Z2197,Z2197⟩,(R Z3237 u31 31)⟩,⟨⟨Z320,(R (R Z5055 u60 60) u124 124),Z320,Z320⟩,⟨Z1406,Z5769,Z1406,Z1406⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7320 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3563⟩,⟨⟨Z563,Z5224,Z563,Z563⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6797,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7575 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5409 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1924,Z6930,Z1924,Z1924⟩,⟨(R Z2810 u56 56),Z7714,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z5654,Z1154,Z1154⟩,⟨Z2230,Z7144,Z2230,Z2230⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z5085 u60 60) u124 124),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1442,(R Z5837 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2360 109),Z7395,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩,⟨⟨Z585,Z5263,Z585,Z585⟩,⟨Z1765,(R Z6824 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z7622,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3854⟩,⟨⟨Z941,Z5453,Z941,Z941⟩,⟨(R u104 Z1966 104),(R Z6980 u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2927 113),Z7752,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R (R Z5506 u60 60) u124 124),Z995,Z995⟩,⟨Z2133,Z7024,Z2133,Z2133⟩,⟨Z3037,Z7823,Z3037,Z3037⟩⟩,⟨⟨Z191,(R (R Z4918 u60 60) u124 124),Z191,Z191⟩,⟨Z1322,Z5707,Z1322,Z1322⟩,⟨Z2257,Z7217,Z2257,Z2257⟩,Z3427⟩,⟨⟨Z501,Z5159,Z501,Z501⟩,⟨(R u29 Z1507 29),Z6715,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u40 40),Z7512,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3680⟩,⟨⟨Z715,Z5305,Z715,Z715⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,⟨(R Z2652 u60 60),(R Z7655 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4051⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5548 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2171,(R Z7095 u88 88),Z2171,Z2171⟩,Z3182⟩,⟨⟨Z291,(R Z5004 u103 103),Z291,Z291⟩,⟨Z1360,(R (R Z5735 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2294 u124 124),Z7259,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3503⟩,⟨⟨Z539,Z5203,Z539,Z539⟩,⟨Z1624,Z6742,Z1624,Z1624⟩,⟨(R u113 Z2513 113),Z7550,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3732⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5349 u60 60) u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1859,Z6881,Z1859,Z1859⟩,⟨Z2769,(R Z7687 u88 88),Z2769,Z2769⟩,Z4151⟩⟩,⟨⟨⟨Z88,(R (R (R Z4638 u60 60) u103 103) u124 124),Z88,Z88⟩,⟨Z1108,(R (R Z5605 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2209,Z7125,Z2209,Z2209⟩,Z3268⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5065 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1415,Z5781,Z1415,Z1415⟩,⟨(R u45 Z2332 45),(R Z7336 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3569⟩,⟨⟨Z567,Z5234,Z567,Z567⟩,⟨Z1723,Z6803,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z7581,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3797⟩,⟨⟨Z906,Z5419,Z906,Z906⟩,⟨(R Z1947 u40 40),Z6952,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2839 u103 103),Z7731,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4698 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u31 31),(R (R Z5660 u60 60) u124 124),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2234,Z7155,Z2234,Z2234⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z5097,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1451,(R (R Z5851 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2364 109),Z7492,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3637⟩,⟨⟨Z599,(R (R Z5274 u60 60) u124 124),Z599,Z599⟩,⟨Z1800,(R Z6828 u88 88),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R Z7633 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3861⟩,⟨⟨Z960,Z5459,Z960,Z960⟩,⟨Z1996,Z6985,Z1996,Z1996⟩,⟨Z2965,Z7758,Z2965,Z2965⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z5523,Z999,Z999⟩,⟨Z2151,Z7044,Z2151,Z2151⟩,⟨Z3045,Z7830,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z195 1),Z4931,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,(R Z5717 u103 103),Z1329,Z1329⟩,⟨(R Z2267 u60 60),(R Z7228 u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3464⟩,⟨⟨Z509,(R (R (R Z5169 u60 60) u103 103) u124 124),Z509,Z509⟩,⟨(R u95 (R u93 Z1582 93) 95),Z6722,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u104 Z2475 104),Z7519,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3707⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z5312,(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1847,Z6855,Z1847,Z1847⟩,⟨(R u120 Z2673 120),(R Z7668 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4578 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1030,Z1030⟩,⟨Z2178,Z7106,Z2178,Z2178⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R Z296 u72 72),(R (R Z5018 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1380,Z5741,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z7278,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3531⟩,⟨⟨Z546,Z5208,Z546,Z546⟩,⟨(R u95 Z1639 95),Z6747,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u113 Z2518 113),Z7556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3738⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5368,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u104 Z1863 104),Z6892,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2776 120),Z7694,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4647 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,(R Z5627 u103 103),Z1119,Z1119⟩,⟨Z2215,Z7132,Z2215,Z2215⟩,Z3293⟩,⟨⟨(R u8 Z356 8),Z5071,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1421,(R (R Z5808 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z7353,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3582⟩,⟨⟨Z574,Z5247,Z574,Z574⟩,⟨Z1753,Z6812,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z7591,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3811⟩,⟨⟨Z923,Z5425,Z923,Z923⟩,⟨(R u104 Z1954 104),(R Z6971 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2877 120),Z7737,(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4706,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1203,(R (R Z5677 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2238,Z7162,Z2238,Z2238⟩,Z3335⟩,⟨⟨Z478,Z5122,Z478,Z478⟩,⟨(R Z1461 u124 124),(R (R Z5861 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2393 45),Z7498,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3644⟩,⟨⟨Z606,Z5284,Z606,Z606⟩,⟨Z1815,Z6833,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z7640 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩,⟨⟨Z981,Z5468,Z981,Z981⟩,⟨(R Z2002 u40 40),Z6994,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2989,Z7777,Z2989,Z2989⟩,(R (R Z4360 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z5529 u60 60) u124 124),Z1003,Z1003⟩,⟨Z2157,Z7066,Z2157,Z2157⟩,⟨(R Z3050 u124 124),Z7844,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z4949 u60 60) u124 124),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1348,Z5723,Z1348,Z1348⟩,⟨Z2272,Z7239,Z2272,Z2272⟩,Z3489⟩,⟨⟨Z522,Z5186,Z522,Z522⟩,⟨(R u95 (R u93 Z1592 93) 95),Z6728,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u49 Z2505 49),Z7529,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3713⟩,⟨⟨(R Z750 u31 31),Z5322,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u104 Z1851 104),Z6866,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2719 113),(R Z7672 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2183,(R Z7112 u88 88),Z2183,Z2183⟩,Z3216⟩,⟨⟨Z300,(R (R Z5039 u60 60) u124 124),Z300,Z300⟩,⟨Z1394,Z5746,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z7309,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3543⟩,⟨⟨Z556,Z5217,Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7568 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5385,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u45 Z1880 45),Z6908,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,Z7702,Z2787,Z2787⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4667,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R Z5644 u60 60) u124 124),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2222,Z7138,Z2222,Z2222⟩,(R u120 Z3304 120)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5076,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R Z1437 u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2356 109),Z7378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3596⟩,⟨⟨Z581,Z5256,Z581,Z581⟩,⟨Z1760,(R Z6819 u88 88),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z7613,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3823⟩,⟨⟨Z932,(R (R Z5440 u60 60) u124 124),Z932,Z932⟩,⟨(R u104 Z1961 104),(R Z6976 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7748,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z4726 u60 60) u124 124),Z175,Z175⟩,⟨(R u8 Z1213 8),(R Z5686 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2242,Z7171,Z2242,Z2242⟩,Z3355⟩,⟨⟨Z486,Z5139,Z486,Z486⟩,⟨(R Z1465 u124 124),(R (R Z5872 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2397 45),(R Z7503 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3652⟩,⟨⟨(R Z613 u80 80),(R Z5290 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1821,Z6837,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z7646 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3878⟩,⟨⟨Z986,(R (R Z5478 u60 60) u124 124),Z986,Z986⟩,⟨(R u120 (R u104 Z2070 104) 120),Z7003,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R Z2994 u124 124),Z7782,(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4411 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5496 u60 60) u124 124),Z992,Z992⟩,⟨(R u109 Z2115 109),Z7019,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3012,Z7819,Z3012,Z3012⟩⟩,⟨⟨(R Z188 u72 72),Z4909,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1261 29),Z5701,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2251,Z7206,Z2251,Z2251⟩,Z3413⟩,⟨⟨Z497,Z5147,Z497,Z497⟩,⟨(R u29 Z1502 29),Z6683,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z7509 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3674⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5301,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1832,Z6843,Z1832,Z1832⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7651 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4542 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R (R Z5539 u60 60) u124 124),Z1009,Z1009⟩,⟨Z2164,Z7086,Z2164,Z2164⟩,Z3169⟩,⟨⟨Z281,(R (R Z4988 u60 60) u124 124),Z281,Z281⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z5730 u103 103),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R Z2291 u124 124),Z7251,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3498⟩,⟨⟨Z535,Z5196,Z535,Z535⟩,⟨Z1606,Z6738,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z7546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3726⟩,⟨⟨(R u16 Z780 16),Z5335,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u104 Z1856 104),Z6875,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2756 u56 56),(R Z7684 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5593,Z1095,Z1095⟩,⟨Z2198,(R Z7117 u88 88),Z2198,Z2198⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z347 u72 72),Z5057,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1410 u89 89),(R (R Z5771 u60 60) u124 124),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2329,Z7330,Z2329,Z2329⟩,Z3564⟩,⟨⟨Z564,Z5229,Z564,Z564⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6799,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7576 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5411,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,(R Z6947 u88 88),Z1943,Z1943⟩,⟨(R u120 Z2815 120),Z7720,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4687,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R Z5655 u103 103),Z1155,Z1155⟩,⟨Z2231,Z7152,Z2231,Z2231⟩,Z3317⟩,⟨⟨Z406,Z5088,Z406,Z406⟩,⟨Z1445,(R (R Z5840 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2361 109),(R Z7489 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩,⟨⟨Z593,(R (R Z5265 u60 60) u124 124),Z593,Z593⟩,⟨Z1770,(R Z6825 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2578 49),Z7625,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3855⟩,⟨⟨Z957,Z5455,Z957,Z957⟩,⟨Z1967,(R Z6981 u88 88),Z1967,Z1967⟩,⟨(R u113 Z2933 113),Z7753,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4450,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,(R (R Z5507 u60 60) u124 124),Z996,Z996⟩,⟨Z2136,Z7029,Z2136,Z2136⟩,⟨Z3041,Z7825,Z3041,Z3041⟩⟩,⟨⟨(R Z192 u72 72),Z4920,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1323,Z5711,Z1323,Z1323⟩,⟨Z2260,Z7220,Z2260,Z2260⟩,Z3430⟩,⟨⟨Z502,Z5160,Z502,Z502⟩,⟨(R u29 Z1509 29),(R Z6719 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2466 104),Z7513,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3682⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z5306,(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R Z1840 u40 40),Z6850,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2660 120),(R Z7658 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R (R Z5556 u60 60) u124 124),Z1024,Z1024⟩,⟨Z2175,Z7098,Z2175,Z2175⟩,Z3183⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨Z1368,Z5736,Z1368,Z1368⟩,⟨(R u45 Z2298 45),Z7260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩,⟨⟨Z542,(R (R Z5205 u60 60) u124 124),Z542,Z542⟩,⟨(R u16 Z1625 16),Z6743,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2514 113),Z7551,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5358,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1860,Z6882,Z1860,Z1860⟩,⟨(R u120 Z2771 120),Z7688,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z5612,Z1111,Z1111⟩,⟨Z2210,Z7128,Z2210,Z2210⟩,Z3274⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5066,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1416,(R (R Z5786 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R Z7340 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3572⟩,⟨⟨Z569,Z5241,Z569,Z569⟩,⟨Z1735,(R Z6806 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z7582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3799⟩,⟨⟨Z907,Z5420,Z907,Z907⟩,⟨(R Z1948 u40 40),Z6953,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7734,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4699 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5661,Z1193,Z1193⟩,⟨Z2235,Z7156,Z2235,Z2235⟩,Z3325⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5099 u60 60) u124 124),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1453,Z5852,Z1453,Z1453⟩,⟨(R u109 Z2365 109),Z7494,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3639⟩,⟨⟨Z600,Z5279,Z600,Z600⟩,⟨(R Z1812 u103 103),Z6829,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7634 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3866⟩,⟨⟨Z962,(R (R Z5461 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1998 u40 40),Z6986,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2970 u60 60),Z7761,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4494,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z5524 u103 103),Z1000,Z1000⟩,⟨Z2152,(R Z7056 u88 88),Z2152,Z2152⟩,⟨(R Z3047 u124 124),Z7831,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4934 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5718,Z1330,Z1330⟩,⟨(R Z2268 u60 60),(R Z7235 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3465⟩,⟨⟨Z510,(R (R Z5175 u60 60) u124 124),Z510,Z510⟩,⟨(R u95 (R u93 Z1583 93) 95),Z6724,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u104 Z2478 104),Z7522,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3708⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z5313,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z1848,Z6863,Z1848,Z1848⟩,⟨(R Z2678 u124 124),(R Z7669 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4579 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,(R Z5564 u103 103),Z1031,Z1031⟩,⟨Z2179,(R Z7108 u88 88),Z2179,Z2179⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z297 u72 72),(R (R Z5026 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1382 u31 31),Z5742,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2312 45),Z7281,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3533⟩,⟨⟨Z547,Z5210,Z547,Z547⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z6759,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2519 113),Z7559,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5370 u60 60) u124 124),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1864,Z6894,Z1864,Z1864⟩,⟨Z2778,Z7696,Z2778,Z2778⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4662 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1121,Z1121⟩,⟨Z2217,Z7134,Z2217,Z2217⟩,(R u120 Z3298 120)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5072,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1424,(R (R Z5814 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z7357,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3585⟩,⟨⟨Z575,Z5249,Z575,Z575⟩,⟨Z1755,Z6813,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z7598,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩,⟨⟨Z926,Z5426,Z926,Z926⟩,⟨Z1956,(R Z6972 u88 88),Z1956,Z1956⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7738,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4722 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1204 8),Z5678,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2239,Z7165,Z2239,Z2239⟩,Z3339⟩,⟨⟨Z482,(R (R Z5124 u60 60) u124 124),Z482,Z482⟩,⟨(R Z1462 u124 124),(R (R Z5866 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2394 45),Z7500,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3647⟩,⟨⟨Z607,(R Z5286 u103 103),Z607,Z607⟩,⟨(R Z1817 u103 103),Z6834,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7642 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩,⟨⟨Z983,(R Z5473 u103 103),Z983,Z983⟩,⟨Z2003,Z6995,Z2003,Z2003⟩,⟨Z2990,Z7778,Z2990,Z2990⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4511,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5533,Z1004,Z1004⟩,⟨Z2158,Z7067,Z2158,Z2158⟩,⟨Z3051,Z7846,Z3051,Z3051⟩⟩,⟨⟨Z247,Z4955,Z247,Z247⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨Z2275,Z7241,Z2275,Z2275⟩,Z3491⟩,⟨⟨Z528,(R (R Z5190 u60 60) u124 124),Z528,Z528⟩,⟨(R u95 (R u93 Z1593 93) 95),Z6729,(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,⟨(R u113 Z2506 113),Z7532,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩,⟨⟨(R u95 Z767 95),(R (R Z5324 u60 60) u124 124),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1852,Z6867,Z1852,Z1852⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7675 u88 88),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4591 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R (R Z5574 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2184,(R Z7113 u88 88),Z2184,Z2184⟩,Z3232⟩,⟨⟨(R u8 Z308 8),(R (R Z5044 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1395,(R (R Z5750 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z7311,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3545⟩,⟨⟨Z559,(R (R Z5219 u60 60) u124 124),Z559,Z559⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6793,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7569 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5392 u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u109 Z1905 109),Z6912,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2804,Z7704,Z2804,Z2804⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4682 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5650 u60 60) u124 124),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2223,Z7139,Z2223,Z2223⟩,(R u120 Z3305 120)⟩,⟨⟨(R u8 Z365 8),Z5077,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1438 u60 60),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2357 109),Z7381,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩,⟨⟨(R u16 Z582 16),Z5259,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1761,(R Z6820 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z7614,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3825⟩,⟨⟨Z933,Z5443,Z933,Z933⟩,⟨(R u104 Z1962 104),(R Z6977 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2893,Z7749,Z2893,Z2893⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z4727 u60 60) u124 124),Z176,Z176⟩,⟨(R u8 Z1215 8),(R (R Z5690 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2243,Z7172,Z2243,Z2243⟩,Z3357⟩,⟨⟨Z488,(R Z5140 u103 103),Z488,Z488⟩,⟨(R u29 Z1470 29),Z6131,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R Z7505 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3653⟩,⟨⟨(R Z614 u80 80),(R Z5291 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1822,Z6838,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z7647 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩,⟨⟨Z988,(R Z5483 u103 103),Z988,Z988⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7004,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z2995 u124 124),Z7786,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4390 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4412 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R (R Z5500 u60 60) u124 124),Z993,Z993⟩,⟨(R u109 Z2121 109),Z7020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z7821,Z3018,Z3018⟩⟩,⟨⟨(R Z189 u72 72),(R Z4913 u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1307,(R (R Z5705 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2253,Z7208,Z2253,Z2253⟩,Z3417⟩,⟨⟨Z498,(R (R Z5154 u60 60) u124 124),Z498,Z498⟩,⟨(R u29 Z1504 29),Z6701,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R Z7510 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5302,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1833,Z6845,Z1833,Z1833⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7653 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4543 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z5540,Z1018,Z1018⟩,⟨Z2166,Z7088,Z2166,Z2166⟩,Z3180⟩,⟨⟨Z282,(R (R Z4999 u60 60) u124 124),Z282,Z282⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z5731 u103 103),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R Z2292 u124 124),Z7255,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3500⟩,⟨⟨Z536,Z5197,Z536,Z536⟩,⟨(R u16 Z1620 16),Z6739,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2511 113),Z7547,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3729⟩,⟨⟨(R u16 Z781 16),(R (R Z5337 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u104 Z1857 104),Z6876,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2757 u56 56),(R Z7685 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4627 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R (R Z5595 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2199,Z7119,Z2199,Z2199⟩,Z3264⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5062,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1413,(R (R Z5776 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z7333 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨Z565,Z5230,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6800,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7577 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩,⟨⟨Z894,(R (R Z5415 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1945 u40 40),Z6949,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2818 120),Z7725,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z5656,Z1158,Z1158⟩,⟨Z2232,Z7153,Z2232,Z2232⟩,Z3318⟩,⟨⟨(R u1 Z408 1),Z5091,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z5844 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u109 Z2362 109),Z7490,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3632⟩,⟨⟨Z594,Z5266,Z594,Z594⟩,⟨Z1788,(R Z6826 u88 88),Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z7629,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3856⟩,⟨⟨Z958,(R Z5456 u103 103),Z958,Z958⟩,⟨Z1968,Z6982,Z1968,Z1968⟩,⟨(R (R Z2942 u89 89) u125 125),Z7754,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4458 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z5516,Z997,Z997⟩,⟨Z2145,Z7034,Z2145,Z2145⟩,⟨Z3042,Z7826,Z3042,Z3042⟩⟩,⟨⟨(R Z193 u72 72),(R Z4929 u103 103),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1327,Z5712,Z1327,Z1327⟩,⟨(R Z2265 u60 60),Z7221,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3462⟩,⟨⟨Z504,(R (R Z5162 u60 60) u124 124),Z504,Z504⟩,⟨(R u95 (R u93 Z1580 93) 95),Z6720,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u104 Z2469 104),Z7515,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3684⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5310 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u104 Z1845 104),Z6851,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2661 120),(R Z7659 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5560 u103 103),Z1025,Z1025⟩,⟨Z2176,Z7100,Z2176,Z2176⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z294 u72 72),(R (R Z5009 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,Z5737,Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z7273,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3527⟩,⟨⟨Z543,Z5206,Z543,Z543⟩,⟨(R u16 Z1626 16),Z6745,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2515 113),Z7552,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨(R u16 Z787 16),(R (R Z5360 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u104 Z1861 104),Z6885,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u120 Z2774 120),Z7690,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4642 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z5614 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2211,Z7130,Z2211,Z2211⟩,Z3280⟩,⟨⟨(R u8 Z354 8),Z5068,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1418,Z5796,Z1418,Z1418⟩,⟨(R u45 Z2334 45),(R Z7341 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨(R u16 Z570 16),Z5242,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1736,Z6807,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z7588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3800⟩,⟨⟨Z920,Z5422,Z920,Z920⟩,⟨(R Z1950 u40 40),(R Z6959 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7735,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z4215⟩⟩,⟨⟨⟨Z139,(R (R Z4700 u60 60) u124 124),Z139,Z139⟩,⟨(R (R Z1197 u85 85) u88 88),Z5667,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2236,Z7158,Z2236,Z2236⟩,Z3328⟩,⟨⟨Z459,Z5104,Z459,Z459⟩,⟨Z1456,(R (R Z5854 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2383 45),Z7495,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3641⟩,⟨⟨Z601,Z5280,Z601,Z601⟩,⟨(R Z1813 u103 103),Z6830,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R Z7636 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3868⟩,⟨⟨Z967,Z5462,Z967,Z967⟩,⟨(R Z1999 u40 40),Z6990,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2978,Z7767,Z2978,Z2978⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4502 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z5525,Z1001,Z1001⟩,⟨Z2154,Z7059,Z2154,Z2154⟩,⟨(R Z3048 u124 124),Z7835,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4935,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,Z5720,Z1333,Z1333⟩,⟨Z2269,(R Z7237 u88 88),Z2269,Z2269⟩,Z3467⟩,⟨⟨Z512,(R (R Z5180 u60 60) u124 124),Z512,Z512⟩,⟨(R u95 (R u93 Z1590 93) 95),Z6725,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R Z2484 u80 80),Z7524,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3710⟩,⟨⟨Z724,Z5316,Z724,Z724⟩,⟨(R u104 Z1849 104),Z6864,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2682 49),(R Z7670 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4580 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R Z5565 u103 103),Z1035,Z1035⟩,⟨Z2180,(R Z7109 u88 88),Z2180,Z2180⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z298,(R Z5031 u103 103),Z298,Z298⟩,⟨(R Z1383 u31 31),(R (R Z5744 u60 60) u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2313 109),Z7285,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩,⟨⟨Z548,Z5211,Z548,Z548⟩,⟨Z1659,(R Z6767 u88 88),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z7565,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩,⟨⟨(R u16 Z793 16),Z5377,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1868,Z6896,Z1868,Z1868⟩,⟨Z2780,Z7698,Z2780,Z2780⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4663 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R (R Z5635 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2219,Z7135,Z2219,Z2219⟩,(R u120 Z3299 120)⟩,⟨⟨(R u8 Z359 8),Z5074,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1425,(R (R Z5815 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z7363,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3589⟩,⟨⟨(R u16 Z576 16),Z5253,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1756,Z6815,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7599,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3818⟩,⟨⟨Z930,Z5430,Z930,Z930⟩,⟨Z1957,(R Z6973 u88 88),Z1957,Z1957⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7739,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z4231⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4723 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1207 8),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2240,Z7169,Z2240,Z2240⟩,Z3351⟩,⟨⟨Z483,Z5131,Z483,Z483⟩,⟨(R Z1463 u124 124),(R (R Z5867 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),(R Z7501 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨Z611,(R Z5287 u103 103),Z611,Z611⟩,⟨Z1818,Z6835,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z7643 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩,⟨⟨Z984,Z5475,Z984,Z984⟩,⟨(R u104 Z2067 104),Z6999,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2991,Z7779,Z2991,Z2991⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R Z5534 u103 103),Z1005,Z1005⟩,⟨Z2159,Z7082,Z2159,Z2159⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z261 8),(R (R Z4963 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1353,(R Z5725 u103 103),Z1353,Z1353⟩,⟨Z2277,Z7242,Z2277,Z2277⟩,Z3493⟩,⟨⟨Z531,(R (R Z5191 u60 60) u124 124),Z531,Z531⟩,⟨(R u95 (R u93 Z1594 93) 95),Z6734,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u113 Z2507 113),Z7533,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3718⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5329,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1853,Z6868,Z1853,Z1853⟩,⟨Z2734,(R Z7677 u88 88),Z2734,Z2734⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R (R Z5578 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2185,(R Z7114 u88 88),Z2185,Z2185⟩,(R Z3234 u31 31)⟩,⟨⟨(R u8 Z309 8),(R (R Z5048 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1396,(R (R Z5751 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z7313,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3546⟩,⟨⟨Z561,Z5221,Z561,Z561⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6794 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7571 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5400 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),(R Z6920 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2807,Z7712,Z2807,Z2807⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4683 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R Z5651 u60 60) u124 124),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨Z2224,Z7142,Z2224,Z2224⟩,Z3306⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5081,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R Z1439 u60 60),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2358 109),Z7385,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3614⟩,⟨⟨(R u16 Z583 16),(R Z5260 u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1762,(R Z6822 u88 88),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z7617,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩,⟨⟨Z934,Z5449,Z934,Z934⟩,⟨(R u104 Z1963 104),(R Z6978 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2895 49),Z7750,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,(R (R Z4728 u60 60) u124 124),Z181,Z181⟩,⟨(R u8 Z1218 8),Z5691,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2244,Z7183,Z2244,Z2244⟩,Z3359⟩,⟨⟨Z491,Z5141,Z491,Z491⟩,⟨(R u29 Z1480 29),Z6167,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2409 109),(R Z7506 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3656⟩,⟨⟨Z615,Z5293,Z615,Z615⟩,⟨Z1826,Z6839,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z7648 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩,⟨⟨Z989,(R (R (R Z5485 u60 60) u103 103) u124 124),Z989,Z989⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z7007,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R Z2996 u124 124),Z7789,(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22370 ok22370)
