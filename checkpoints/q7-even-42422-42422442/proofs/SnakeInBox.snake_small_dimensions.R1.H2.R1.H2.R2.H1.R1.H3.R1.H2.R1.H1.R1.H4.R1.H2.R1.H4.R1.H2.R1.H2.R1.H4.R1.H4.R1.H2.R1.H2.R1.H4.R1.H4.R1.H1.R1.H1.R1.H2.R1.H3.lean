import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s22349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923975214694486) (lf 57349) (lf 57349)) (node (lf 35737416622125) (lf 8265105220901695832128) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 738667307118788620) (lf 66526426882121) (lf 66526426882121)) (lf 8523800687)) (node (node (lf 81000834017446539126980612) (lf 9150359765465805717532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056383) (lf 114359611817992) (lf 2056383) (lf 2056383)) (lf 843877) (lf 3457325)) (node (node (lf 237595) (lf 864785697729937452) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 138001863180310) (lf 117111747289221) (lf 117111747289221)) (lf 136904835899561) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 105564793733166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130856783577290) (lf 129752774836312) (lf 130856783577290) (lf 130856783577290)) (lf 136905641074869) (lf 139649252352126))) (node (node (node (lf 7158066364012550996100) (lf 1144050655733727352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 7674638246268285353998) (lf 1810587) (lf 1810587)) (lf 8120967233)) (node (node (lf 1171471) (lf 7896125283639350624284) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 76974068498444) (lf 12953559213) (lf 12953559213)) (lf 1990819) (lf 3408193)) (node (node (lf 10551960982613777399822) (lf 13691584588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047094345) (lf 1130511269750145062) (lf 7047094345) (lf 7047094345)) (lf 68726792233005) (lf 900809545336029200)) (node (node (lf 15772000427) (lf 9150593962542034059310) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 1130538762238869612) (lf 15101206729) (lf 15101206729)) (lf 140204444672243) (lf 819750800632234030))) (node (node (node (lf 1105927) (lf 9150359758868735950864) (lf 1105927) (lf 1105927)) (node (lf 11437260579116744491030) (lf 9371954912317672259668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241820701) (lf 792723700276658212) (lf 6241820701) (lf 6241820701)) (lf 3195149)) (node (node (lf 44531361898509) (lf 11275583518) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 1107970729880502284) (lf 4228243487) (lf 4228243487)) (lf 16443613413) (lf 3457357)) (node (node (lf 1335331) (lf 7527082324569524437036) (lf 1335331) (lf 1335331)) (node (lf 127557309112516) (lf 936845489918836784) (lf 127557309112516) (lf 127557309112516)) (lf 1957999) (lf 810737553593761820)) (node (node (lf 130304007577765) (lf 116560312827956) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 792723697592205320) (lf 48933972254741) (lf 48933972254741)) (lf 9372063017957162926262) (lf 864791194952532022))) (node (node (node (lf 1188989884648439812) (lf 116557896908816) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1581225) (lf 139654620758136) (lf 1581225) (lf 1581225)) (node (lf 8523603999) (lf 1062957271447437380) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 11879456909) (lf 105563719991326) (lf 11879456909) (lf 11879456909)) (node (lf 1581245) (lf 137999849668628) (lf 1581245) (lf 1581245)) (lf 16577798375) (lf 3178857)) (node (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 1130533261996294212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224480056519836713138) (lf 918823944785068062)) (node (node (lf 25841409253391) (lf 9298167919530025418806) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 1062957271447273480) (lf 65426915254295) (lf 65426915254295)) (lf 136905708437736) (lf 1144019869408149568)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (node (lf 1369121227842879504) (lf 9150593972437638709312) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769417) (lf 6493992581253686394892) (lf 66526963769417) (lf 66526963769417)) (lf 1148555360443547838)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (node (lf 2056363) (lf 127553751547912) (lf 2056363) (lf 2056363)) (lf 1892581) (lf 3178801)) (node (node (lf 1269907) (lf 11544100908) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 747687708499165220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117020816129425576) (lf 3359103)) (node (node (lf 128104447402149) (lf 109962840309806) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783577230) (lf 138005219033176) (lf 130856783577230) (lf 130856783577230)) (lf 9298276040563618513108) (lf 819749701120606252))) (node (node (node (lf 2483101701) (lf 9150287701274697891856) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 9150539935839179931724) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 882783598196326414) (lf 1826971) (lf 1826971)) (lf 3219847)) (node (node (lf 9961376916589078724614) (lf 8265096193911231774748) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12685058205) (lf 747682759690207244) (lf 12685058205) (lf 12685058205)) (lf 7852597349) (lf 3195205)) (node (node (lf 1302673) (lf 1008923975550238806) (lf 1302673) (lf 1302673)) (node (lf 7047028745) (lf 137999850078246) (lf 7047028745) (lf 7047028745)) (lf 139104127639725) (lf 1008895936393117712)) (node (node (lf 26941055131685) (lf 138550143057966) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 1130538762775740532) (lf 114912724066449) (lf 114912724066449)) (lf 140204444672215) (lf 1008901984982138926))) (node (node (node (lf 73735) (lf 98965710602256) (lf 73735) (lf 73735)) (node (lf 1499317) (lf 123159664394326) (lf 1499317) (lf 1499317)) (node (lf 15101305037) (lf 9002947946860493013028) (lf 15101305037) (lf 15101305037)) (lf 3375377)) (node (node (lf 26939175837705) (lf 9150359766565317345310) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953575599) (lf 792718756098211854) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3424597)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1130531061630828592) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 918841536836894748)) (node (node (lf 130304812884109) (lf 9298167918430513791028) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632852) (lf 882796790993436680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393817) (lf 12215148598))) (node (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 1116998272919437480) (lf 85221546491912) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1827031) (lf 1044949469739286608) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 1543675923) (lf 112160789856286) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 138001863180308) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 3178861)) (node (node (lf 8412526040113556504708) (lf 9150593961442522431532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 114359611883600) (lf 130306155323533) (lf 130306155323533)) (lf 66528305913909) (lf 13087522846)) (node (node (lf 91276186993368266130636814) (lf 139650191573046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 114355115524104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 1144037461594194016) (lf 1597573) (lf 1597573)) (node (lf 97318524526737) (lf 138551351017536) (lf 97318524526737) (lf 97318524526737)) (node (lf 1007709) (lf 882782498684698636) (lf 1007709) (lf 1007709)) (lf 8523849825)) (node (node (lf 112711552835717) (lf 7527136358968959959068) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 130852286480392) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3359031)) (node (node (lf 10478164998020038606868) (lf 12080971828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1468229559387750406) (lf 1044925283906158628) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1117020815994978472) (lf 734172510832263184)) (node (node (lf 128104984289445) (lf 112161863598126) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388905489) (lf 1099005862830047336) (lf 44535388905489) (lf 44535388905489)) (lf 9298262528114529304756) (lf 954857689941966892))) (node (node (node (lf 4630618117) (lf 783718703803252752) (lf 4630618117) (lf 4630618117)) (node (lf 11363464594523139899412) (lf 9371954907919625748556) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056395) (lf 792723697592205332) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 10671497359) (lf 123155772080156) (lf 10671497359) (lf 10671497359)) (node (lf 16980091037) (lf 936833944040112140) (lf 16980091037) (lf 16980091037)) (lf 7315693605) (lf 3342661)) (node (node (lf 1581213) (lf 1144037461929738336) (lf 1581213) (lf 1581213)) (node (lf 57729259970569) (lf 1130533259983028262) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845) (lf 1116982327450206224)) (node (node (lf 59926672416781) (lf 8265006135112823734324) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 936825693675814920) (lf 14430150867) (lf 14430150867)) (lf 140204310421687) (lf 1135002774548742190))) (node (node (node (lf 188423) (lf 105562780467216) (lf 188423) (lf 188423)) (node (lf 1499305) (lf 138552827412566) (lf 1499305) (lf 1499305)) (node (lf 14832803997) (lf 9076861025044543668262) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 10035389073414974177288) (lf 9150368773764572102686) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 17114325175) (lf 1130531059349127182) (lf 17114325175) (lf 17114325175)) (lf 860263) (lf 3211609)) (node (node (lf 10773132750418740527108) (lf 8265042159511796252716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1098975076504469552) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 13087506460)) (node (node (lf 8707709976289488486540) (lf 8265006136212335362102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120960574963908) (lf 96762929217544) (lf 120960574963908) (lf 120960574963908)) (lf 8121131113) (lf 954868685058244672))) (node (node (node (lf 1155085) (lf 9150296715071022415900) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 10402054152) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 9076861061328427384936) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 46732801187861) (lf 123155906297886) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953868503918762827780) (lf 138004279394324) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1621361843598311524) (lf 3244399)) (node (node (lf 100617059377319) (lf 139649520484396) (lf 100617059377319) (lf 100617059377319)) (node (lf 8117504253868195217548) (lf 1062963871671484496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320661) (lf 95668787241006)) (node (node (lf 131403519221903) (lf 7822338327135587500096) (lf 131403519221903) (lf 131403519221903)) (node (lf 16510542034) (lf 130849266401288) (lf 16510542034) (lf 16510542034)) (lf 8389566573) (lf 13691805772)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827037) (lf 792711602964168718) (lf 1827037) (lf 1827037)) (lf 8523620417)) (node (node (lf 7527046280383705464964) (lf 7527172387765978988572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094074909) (lf 135250333057032) (lf 4094074909) (lf 4094074909)) (lf 1892515) (lf 3473723)) (node (node (lf 990895282651873420) (lf 918844286421270600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5973286981) (lf 1107975678689460260) (lf 5973286981) (lf 5973286981)) (lf 15906726091) (lf 810737552788455440)) (node (node (lf 1400875) (lf 9150539919346505515054) (lf 1400875) (lf 1400875)) (node (lf 1513254010118275088) (lf 1130534364192292972) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 69827109511223) (lf 1116987276527599660))) (node (node (node (lf 11074117765) (lf 11275468816) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574692) (lf 9298276018015710412876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321749) (lf 936838887815544854) (lf 6510321749) (lf 6510321749)) (lf 3227913)) (node (node (lf 6420178585566483398790) (lf 136349911810076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362592287) (lf 1062934733606715404) (lf 4362592287) (lf 4362592287)) (lf 15906709733) (lf 3260743)) (node (node (lf 1843345) (lf 7527055302971760164908) (lf 1843345) (lf 1843345)) (node (lf 57730333745161) (lf 1130537658029604902) (lf 57730333745161) (lf 57730333745161)) (lf 1067481769849749676) (lf 92369916755996)) (node (node (lf 97318390292621) (lf 7527172400960118521908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 936826793187459080) (lf 14430134419) (lf 14430134419)) (lf 9372063017957968363734) (lf 1008905283517022260))) (node (node (node (lf 40133315338245) (lf 8265042144118633463824) (lf 40133315338245) (lf 40133315338245)) (node (lf 16711688373) (lf 139653010145376) (lf 16711688373) (lf 16711688373)) (node (lf 6510338135) (lf 9076861030542101807152) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 97316511015053) (lf 100066161770526) (lf 97316511015053) (lf 97316511015053)) (node (lf 9371810785588483047582) (lf 1130534357884059662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7449927719) (lf 3375457)) (node (node (lf 95119098552453) (lf 8265060173910305767468) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551661581) (lf 138001863344196) (lf 59928551661581) (lf 59928551661581)) (lf 16443662547) (lf 783715955963707422)) (node (node (lf 26941189349415) (lf 9150503894947532996662) (lf 26941189349415) (lf 26941189349415)) (node (lf 134155184283844) (lf 1107982273275625480) (lf 134155184283844) (lf 134155184283844)) (lf 136905775554793) (lf 12886237248))) (node (node (node (lf 24740957921293) (lf 7084324429206577840156) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056381) (lf 96767425511432) (lf 2056381) (lf 2056381)) (lf 12986944728738600517712) (lf 3309863)) (node (node (lf 47830836371475) (lf 138549069316126) (lf 47830836371475) (lf 47830836371475)) (node (lf 117111747322053) (lf 138005084798996) (lf 117111747322053) (lf 117111747322053)) (lf 1621361843598295112) (lf 3482023)) (node (node (lf 127004935774343) (lf 8264961095818015064110) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898083468) (lf 1130537660848177232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028069) (lf 116559508168788)) (node (node (lf 8781442908838841073806) (lf 8265096213702441074752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603593) (lf 6493893502061884063756) (lf 48934106603593) (lf 48934106603593)) (lf 1139548161054572732) (lf 14228414548))))) (node (node (node (node (node (lf 90117) (lf 14362632278) (lf 90117) (lf 90117)) (node (lf 26941189365777) (lf 117660629778496) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332287332425) (lf 792710503452540940) (lf 53332287332425) (lf 53332287332425)) (lf 115457101795695841518534718)) (node (node (lf 95117487743115) (lf 7895990175650529263644) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466539) (lf 138002668584968) (lf 1466539) (lf 1466539)) (lf 876645) (lf 3359023)) (node (node (lf 253979) (lf 900814494748966956) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 127553751547926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108474212521) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 9150449847353957941294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122059750981774) (lf 138004547862616) (lf 122059750981774) (lf 122059750981774)) (lf 139104664461525) (lf 783720904101576748))) (node (node (node (lf 1089541) (lf 1144052854756982908) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 792711605648752654) (lf 1827027) (lf 1827027)) (lf 1729451534465105984)) (node (node (lf 17043571204107) (lf 112160655638556) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953559197) (lf 137998104690700) (lf 12953559197) (lf 12953559197)) (lf 8929278100447367282850) (lf 3473729)) (node (node (lf 86441664369572064459407374) (lf 14228455508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5436416009) (lf 936839992360697894) (lf 5436416009) (lf 5436416009)) (lf 13429788191944845590572) (lf 900827137522073616)) (node (node (lf 15772016811) (lf 9298167915131978907694) (lf 15772016811) (lf 15772016811)) (node (lf 14027399313) (lf 1130537662861443182) (lf 14027399313) (lf 14027399313)) (lf 136905775538391) (lf 918829992434565166))) (node (node (node (lf 1006706695) (lf 7895990169053459496976) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578662) (lf 136353669906516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241755165) (lf 882795692824231972) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 26939175854089) (lf 7379472335485979164702) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341871) (lf 738675560569667598) (lf 8523341871) (lf 8523341871)) (lf 15906676933) (lf 3178833)) (node (node (lf 303139) (lf 98967589650476) (lf 303139) (lf 303139)) (node (lf 15570903236) (lf 96767425839152) (lf 15570903236) (lf 15570903236)) (lf 1648378493627318318) (lf 819744752848519196)) (node (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327403610133) (lf 936838887815544840) (lf 64327403610133) (lf 64327403610133)) (lf 2039929) (lf 918834390481076278))) (node (node (node (lf 1188989885118226438) (lf 117657408552976) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16711688361) (lf 139654889193596) (lf 16711688361) (lf 16711688361)) (node (lf 15101321431) (lf 1098986069003272260) (lf 15101321431) (lf 15101321431)) (lf 3440927)) (node (node (lf 14026940557) (lf 9150449838557864919070) (lf 14026940557) (lf 14026940557)) (node (lf 12953559217) (lf 96767425511444) (lf 12953559217) (lf 12953559217)) (lf 15638257831) (lf 3211625)) (node (node (lf 8412526040113757855906) (lf 117659287601196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871749) (lf 1071964473856475204) (lf 130305886871749) (lf 130305886871749)) (lf 2007157) (lf 954852741804097566)) (node (node (lf 61026049810471) (lf 9371954895824997842998) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839151127) (lf 1071964470836232200) (lf 5839151127) (lf 5839151127)) (lf 1024123) (lf 918844280247222307)))) (node (node (node (node (lf 1138821) (lf 15033983072) (lf 1138821) (lf 1138821)) (node (lf 1369129474381414416) (lf 9298167925027583557696) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12691900403601495457864) (lf 6494001588452941152268) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1148555359906676926)) (node (node (lf 112710479126669) (lf 9150395794262824747036) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150015983770) (lf 138004279394312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925349) (lf 3244337)) (node (node (lf 1269899) (lf 864786797241565230) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 792723704772952100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1049465172316979368) (lf 3383707)) (node (node (lf 128104984289447) (lf 7822338317239982850094) (lf 128104984289447) (lf 128104984289447)) (node (lf 130856783528078) (lf 1062977065811017832) (lf 130856783528078) (lf 130856783528078)) (lf 9298276040563618513076) (lf 900814494413422636))) (node (node (node (lf 4630585349) (lf 7379409277394614468624) (lf 4630585349) (lf 4630585349)) (node (lf 29140480991253) (lf 117661435084876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 936826793724870670) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 9961448974183116652550) (lf 9150539909450900865052) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091061) (lf 1130494775330652172) (lf 16980091061) (lf 16980091061)) (lf 7047258181) (lf 3227973)) (node (node (lf 1581215) (lf 14362673238) (lf 1581215) (lf 1581215)) (node (lf 57729796874309) (lf 1044926383417786406) (lf 57729796874309) (lf 57729796874309)) (lf 130307900154029) (lf 1008913528579162128)) (node (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 639588113840177160) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204444672183) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 7379517363785671557136) (lf 2617368583) (lf 2617368583)) (node (lf 16711606453) (lf 9150593984532266614870) (lf 16711606453) (lf 16711606453)) (node (lf 16980386013) (lf 9076734923155465437220) (lf 16980386013) (lf 16980386013)) (lf 3408145)) (node (node (lf 44531361882121) (lf 7379481342685233922078) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953575583) (lf 882790748645785614) (lf 12953575583) (lf 12953575583)) (lf 15369543845) (lf 3539285)) (node (node (lf 1400995) (lf 105564659515436) (lf 1400995) (lf 1400995)) (node (lf 1679563) (lf 1062946279485440048) (lf 1679563) (lf 1679563)) (lf 17114718439) (lf 954852741669879836)) (node (node (lf 6936768500368374268044) (lf 136351522422836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470319301) (lf 91265370996744) (lf 134704470319301) (lf 134704470319301)) (lf 8121147497) (lf 1116992774085738550))) (node (node (node (lf 13624254603) (lf 139647641436176) (lf 13624254603) (lf 13624254603)) (node (lf 499763) (lf 85221680726024) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 1098992666073038928) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 115460667555987) (lf 9150503881753393463326) (lf 115460667555987) (lf 115460667555987)) (node (lf 1728707) (lf 138002668584980) (lf 1728707) (lf 1728707)) (lf 1108016365787996326) (lf 3244397)) (node (node (lf 1368103) (lf 9371954890327439704108) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 138002668650576) (lf 130306960629957) (lf 130306960629957)) (lf 68727329169461) (lf 1134996726899245086)) (node (node (lf 91277957943850287122169870) (lf 7822320312737077985344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135254830145746) (lf 1044949469739221000) (lf 135254830145746) (lf 135254830145746)) (lf 2056435) (lf 954875282128011340)))) (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (node (lf 97318524493969) (lf 139650862661696) (lf 97318524493969) (lf 97318524493969)) (node (lf 778315) (lf 8560172032700990390284) (lf 778315) (lf 778315)) (lf 8523849793)) (node (node (lf 112711552966797) (lf 8265006121918684200988) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575901) (lf 138004682096648) (lf 4362575901) (lf 4362575901)) (lf 1925351) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 12215189558) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 179227241136134) (lf 1062939682415673380) (lf 179227241136134) (lf 179227241136134)) (lf 1925227) (lf 734173610343907344)) (node (node (lf 15637749925) (lf 9150503890549486485550) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395921) (lf 1130537662458789992) (lf 53331750395921) (lf 53331750395921)) (lf 9298276040562678857908) (lf 1008900885470511148))) (node (node (node (lf 2483200005) (lf 864783497096069136) (lf 2483200005) (lf 2483200005)) (node (lf 11363716799950764785684) (lf 136353133035596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1663131) (lf 936838887815544852) (lf 1663131) (lf 1663131)) (lf 3482023)) (node (node (lf 11745239183) (lf 9150593952646429409308) (lf 11745239183) (lf 11745239183)) (node (lf 1564735) (lf 85221547114508) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3162439)) (node (node (lf 1843357) (lf 16644374648) (lf 1843357) (lf 1843357)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (lf 139104127393965) (lf 1134996725959720976)) (node (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 76971719622664) (lf 16309199059) (lf 16309199059)) (lf 140204310323415) (lf 1144009973803499566))) (node (node (node (lf 319495) (lf 7527172381168909221904) (lf 319495) (lf 319495)) (node (lf 16711606441) (lf 139652339056726) (lf 16711606441) (lf 16711606441)) (node (lf 16980353229) (lf 9076897053841562697766) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 10035389090457605750796) (lf 98966650126366) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819226783) (lf 1062934733740933134) (lf 12819226783) (lf 12819226783)) (lf 7047274535) (lf 3277145)) (node (node (lf 10773348923200854310916) (lf 109962706092076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 1107982275759226928) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696983726) (lf 1144003926019784732)) (node (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134155184283858) (lf 1062946276330831880) (lf 134155184283858) (lf 134155184283858)) (lf 8121131097) (lf 963875884313002048))) (node (node (node (lf 15944059559947) (lf 918826693429919772) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548467) (lf 90170355646472) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 9076870070726705397868) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 10182836931262867980292) (lf 9298167906335885885470) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940561512800755716) (lf 129752774836244) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1621353597059760200) (lf 3285391)) (node (node (lf 96218610196615) (lf 98967723868206) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707800064226900869260) (lf 1130533262801600592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641320629) (lf 107214062026798)) (node (node (lf 131403384938639) (lf 112163071557696) (lf 131403384938639) (lf 131403384938639)) (node (lf 16510599383) (lf 134148203937800) (lf 16510599383) (lf 16510599383)) (lf 139104664527069) (lf 1144026466477916236)))) (node (node (node (node (lf 1204363) (lf 17046986878) (lf 1204363) (lf 1204363)) (node (lf 864788446912544936) (lf 8265105225299742343240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810643) (lf 792711602964185102) (lf 1810643) (lf 1810643)) (lf 8389599329)) (node (node (lf 7527046286980976582794) (lf 8265042150715703230492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8389107765) (lf 138005219033096) (lf 8389107765) (lf 8389107765)) (lf 1925315) (lf 3506491)) (node (node (lf 1302559) (lf 954873083440300104) (lf 1302559) (lf 1302559)) (node (lf 7047028805) (lf 792724804284579878) (lf 7047028805) (lf 7047028805)) (lf 16040943819) (lf 819744752043212816)) (node (node (lf 3154485291) (lf 8265105211006091182126) (lf 3154485291) (lf 3154485291)) (node (lf 14027432137) (lf 1099008061853302892) (lf 14027432137) (lf 14027432137)) (lf 66528440148023) (lf 1135001675037114412))) (node (node (node (lf 13221601413) (lf 7379472327789397770256) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 135247849783318) (lf 6510321741) (lf 6510321741)) (lf 3293449)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (lf 16443580645) (lf 3293511)) (node (node (lf 1843393) (lf 7895990184446622285868) (lf 1843393) (lf 1843393)) (node (lf 128107132035269) (lf 1107976778201088038) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930401964) (lf 774708756574732316)) (node (node (lf 130304007577771) (lf 109963242962996) (lf 130304007577771) (lf 130304007577771)) (node (lf 8929188018558074372242) (lf 78071231266824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372063017957968363702) (lf 12080930868))) (node (node (node (lf 1188959098322862084) (lf 109960827043856) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482921) (lf 9298276029010826690656) (lf 1482921) (lf 1482921)) (node (lf 8523620447) (lf 9076897059339120836656) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 114908697059469) (lf 9150404802561591132190) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581121) (lf 1130537656418992142) (lf 1581121) (lf 1581121)) (lf 974951) (lf 3408225)) (node (node (lf 99517145063557) (lf 112161729380396) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344237589254090412032012) (lf 1044942876092203076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275) (lf 810737553727979550)) (node (node (lf 26941189316623) (lf 116560447045686) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 936856480001851400) (lf 1761367) (lf 1761367)) (lf 16712130805) (lf 13087801408))) (node (node (node (lf 42333143965709) (lf 7527046286976412385308) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 138000520839176) (lf 1564851) (lf 1564851)) (lf 15101321425) (lf 3326247)) (node (node (lf 47832447049751) (lf 139648580960286) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 90170355646486) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915977) (lf 3277173)) (node (node (lf 127005338427527) (lf 100067235512366) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040730827) (lf 1130538760359821392) (lf 16040730827) (lf 16040730827)) (lf 139104933028053) (lf 116561320149076)) (node (node (lf 8781505959783715651726) (lf 116561118134336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882133) (lf 7674485122781442850828) (lf 66526426882133) (lf 66526426882133)) (lf 1139548160517701820) (lf 14228676692))))) (node (node (node (node (node (lf 90119) (lf 14362894422) (lf 90119) (lf 90119)) (node (lf 35737416622097) (lf 9150548936441364922432) (lf 35737416622097) (lf 35737416622097)) (node (lf 66526963769429) (lf 792710503452557324) (lf 66526963769429) (lf 66526963769429)) (lf 1148555360443678942)) (node (node (lf 112709673787531) (lf 8264925057125391384604) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466523) (lf 10402594824) (lf 1466523) (lf 1466523)) (lf 843811) (lf 3408175)) (node (node (lf 1286299) (lf 918828893258481708) (lf 1286299) (lf 1286299)) (node (lf 7822338331541218279556) (lf 129752774836246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835670185) (lf 3219847)) (node (node (lf 97318121824421) (lf 9371810776238875213870) (lf 97318121824421) (lf 97318121824421)) (node (lf 130855844003982) (lf 138004682096728) (lf 130855844003982) (lf 130855844003982)) (lf 139104664461493) (lf 878297596391964716))) (node (node (node (lf 872488965) (lf 7379400270195359711248) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 8265096220299510841420) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 8560081961807954444302) (lf 1827019) (lf 1827019)) (lf 3162371)) (node (node (lf 17043571204103) (lf 9150503880653881835548) (lf 17043571204103) (lf 17043571204103)) (node (lf 16980123837) (lf 85221546573836) (lf 16980123837) (lf 16980123837)) (lf 1876069) (lf 3547567)) (node (node (lf 999903581552459918) (lf 1117009267095699540) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047159881) (lf 1130517866820010022) (lf 7047159881) (lf 7047159881)) (lf 13429720636300764741676) (lf 954852740864573456)) (node (node (lf 8633859947400709554314) (lf 9371954891426951331886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206673) (lf 1108016360619688046) (lf 15101206673) (lf 15101206673)) (lf 136905775538359) (lf 918841538044854318))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 11437512784544503578646) (lf 138552693194836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369885) (lf 936838888352776228) (lf 8389369885) (lf 8389369885)) (lf 3162383)) (node (node (lf 44531361898505) (lf 8264916051025648255006) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 747682759824424974) (lf 8523341855) (lf 8523341855)) (lf 15906676901) (lf 3211601)) (node (node (lf 319523) (lf 100067101294636) (lf 319523) (lf 319523)) (node (lf 15570960585) (lf 138000521166896) (lf 15570960585) (lf 15570960585)) (lf 17114718443) (lf 864780749122306076)) (node (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 90165859352584) (lf 64327135043605) (lf 64327135043605)) (lf 8121147509) (lf 954863187500105782))) (node (node (node (lf 1188989885118226436) (lf 123154966773776) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 2040001) (lf 129752774959212) (lf 2040001) (lf 2040001)) (node (lf 1843423) (lf 1107993268392230980) (lf 1843423) (lf 1843423)) (lf 3473695)) (node (node (lf 14027202705) (lf 9371810767442782191646) (lf 14027202705) (lf 14027202705)) (node (lf 1581233) (lf 138000520839188) (lf 1581233) (lf 1581233)) (lf 16577847527) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 9150548925446248644652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323589) (lf 1130537660042870852) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867093) (lf 1008895937332641822)) (node (node (lf 34637770711055) (lf 136351656640566) (lf 34637770711055) (lf 34637770711055)) (node (lf 6376054807) (lf 1098986069003108360) (lf 6376054807) (lf 6376054807)) (lf 1040507) (lf 918844288233209928)))) (node (node (node (node (lf 1204357) (lf 1117015863829921888) (lf 1204357) (lf 1204357)) (node (lf 97318524526761) (lf 9371954901322555981888) (lf 97318524526761) (lf 97318524526761)) (node (lf 778333) (lf 7674638245168773726220) (lf 778333) (lf 778333)) (lf 9408965512754617893054)) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 129752774836232) (lf 1548349) (lf 1548349)) (lf 1990885) (lf 3309873)) (node (node (lf 1286173) (lf 11678318638) (lf 1286173) (lf 1286173)) (node (lf 179226167279622) (lf 882795697320525860) (lf 179226167279622) (lf 179226167279622)) (lf 9150634525732254580904) (lf 3506559)) (node (node (lf 15637749927) (lf 7896125293534955274286) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1071984265065775208) (lf 1712209) (lf 1712209)) (lf 9298276040563618382004) (lf 918828892922937388))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 9150548943038434689100) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 1044913185855569934) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 9731956875) (lf 117658213859356) (lf 9731956875) (lf 9731956875)) (node (lf 12684992669) (lf 792718755963994124) (lf 12684992669) (lf 12684992669)) (lf 7047258149) (lf 3260741)) (node (node (lf 1843359) (lf 15033761888) (lf 1843359) (lf 1843359)) (node (lf 57730333745221) (lf 1130531060959739942) (lf 57730333745221) (lf 57730333745221)) (lf 139104127590605) (lf 10939924496)) (node (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 792710503452475400) (lf 1728595) (lf 1728595)) (lf 136905775440087) (lf 13087653934))) (node (node (node (lf 122887) (lf 100065222246416) (lf 122887) (lf 122887)) (node (lf 12953510057) (lf 9298167937122211463254) (lf 12953510057) (lf 12953510057)) (node (lf 14832804045) (lf 9076861023945032040484) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 44533509398541) (lf 8264925058224903012382) (lf 44533509398541) (lf 44533509398541)) (node (lf 17114341567) (lf 137998239465486) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 3424599)) (node (node (lf 1466531) (lf 7527172396562072010796) (lf 1466531) (lf 1466531)) (node (lf 1925323) (lf 1130533260654116912) (lf 1925323) (lf 1925323)) (lf 140203773452463) (lf 1008895937198424092)) (node (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007206597) (lf 882802288551657480) (lf 134705007206597) (lf 134705007206597)) (lf 8121147481) (lf 1135007172595253302))) (node (node (node (lf 11476787339) (lf 8264852999531353325596) (lf 11476787339) (lf 11476787339)) (node (lf 417835) (lf 10402037768) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 9076861048134287851600) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 29139004465171) (lf 116558836432926) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 16845045780) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3309933)) (node (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1044949473161969744) (lf 130305886822541) (lf 130305886822541)) (lf 112434676557187077582389332) (lf 1144003926154002462)) (node (node (lf 97318524477583) (lf 109964048269376) (lf 97318524477583) (lf 97318524477583)) (node (lf 14899929298) (lf 127550328864776) (lf 14899929298) (lf 14899929298)) (lf 2056427) (lf 1008918477656555596)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 9298276011418640646208) (lf 106114751766697) (lf 106114751766697)) (node (lf 1007711) (lf 1044912086343942156) (lf 1007711) (lf 1007711)) (lf 8523817057)) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389140541) (lf 134150821412872) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3359035)) (node (node (lf 85837127663780156267462668) (lf 1008911880922333248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 1071946881670430756) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 774708755769425936)) (node (node (lf 15637815465) (lf 8265096203806836424750) (lf 15637815465) (lf 15637815465)) (node (lf 53331750363153) (lf 1108013062084804712) (lf 53331750363153) (lf 53331750363153)) (lf 2023543) (lf 11544059948))) (node (node (node (lf 4630683653) (lf 900812294115098640) (lf 4630683653) (lf 4630683653)) (node (lf 16443154611) (lf 138552156323916) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956932425629850) (lf 1108015258624950292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 11745222791) (lf 9298167905236374257692) (lf 11745222791) (lf 11745222791)) (node (lf 4362592311) (lf 76974069055500) (lf 4362592311) (lf 4362592311)) (lf 7852564517) (lf 3211591)) (node (node (lf 15100780689) (lf 16912810108) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (lf 1135037413930598604) (lf 1144003925214478352)) (node (node (lf 90671650296583557193433100) (lf 9150449850652492824628) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916691) (lf 792711602964119560) (lf 14295916691) (lf 14295916691)) (lf 140204310323383) (lf 864790095440904244))) (node (node (node (lf 11208351879) (lf 7822320286348798918672) (lf 11208351879) (lf 11208351879)) (node (lf 2039991) (lf 136354475212896) (lf 2039991) (lf 2039991)) (node (lf 14832738461) (lf 882802289893998640) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 10035389090457605734408) (lf 9150395795362336374814) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 17114325167) (lf 1130533258372415502) (lf 17114325167) (lf 17114325167)) (lf 7986864231) (lf 3473755)) (node (node (lf 10773348927598900822020) (lf 7822338316140471222316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 936856485035114564) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395) (lf 92369916772382)) (node (node (lf 8707709976289488437388) (lf 109963377180726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497220) (lf 1071953475719790600) (lf 134154714497220) (lf 134154714497220)) (lf 66528306077785) (lf 1008911880586788928))) (node (node (node (lf 24740152582155) (lf 954855490448949276) (lf 24740152582155) (lf 24740152582155)) (node (lf 1548459) (lf 91269867290632) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 9076897092324469669996) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 10182981046450943836164) (lf 9371954882630858309662) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910847266820) (lf 138004547862548) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 13282196222757368004680) (lf 3309935)) (node (node (lf 127005338443943) (lf 9150395804158429397038) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132620) (lf 1071971070926241872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213) (lf 109964250382408)) (node (node (lf 7010555477762724118670) (lf 9150503900445091135552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135254830145746) (lf 135247849783304) (lf 135254830145746) (lf 135254830145746)) (lf 1139548161054703836) (lf 963886881576763476)))) (node (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810635) (lf 6493992582353198022670) (lf 1810635) (lf 1810635)) (lf 8389599297)) (node (node (lf 7527046286980775231620) (lf 109961632350236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094009373) (lf 698136016963354636) (lf 4094009373) (lf 4094009373)) (lf 1925283) (lf 3350935)) (node (node (lf 10551816850382935736334) (lf 13423149128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4899512329) (lf 1130500274633703462) (lf 4899512329) (lf 4899512329)) (lf 9224444023324234301610) (lf 864780748316999696)) (node (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 15101206733) (lf 1130537662727225452) (lf 15101206733) (lf 15101206733)) (lf 69826975031351) (lf 1144008874291871788))) (node (node (node (lf 13221798021) (lf 7527046280379342618640) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 123159530176596) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 1108015258624950294) (lf 6510321693) (lf 6510321693)) (lf 3326217)) (node (node (lf 9346855575561) (lf 139648446742556) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309039) (lf 1071941932861472780) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3342663)) (node (node (lf 15101075601) (lf 8264925065921484406828) (lf 15101075601) (lf 15101075601)) (node (lf 127557309112516) (lf 1130538757541249062) (lf 127557309112516) (lf 127557309112516)) (lf 9298226494919463764140) (lf 783715955829489692)) (node (node (lf 130303739125901) (lf 112162266251316) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 5905743880) (lf 1744981) (lf 1744981)) (lf 9372063017957968232630) (lf 1135006073083625524))) (node (node (node (lf 9740205138888510980100) (lf 112159850332176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711590057) (lf 9372081019704308629600) (lf 16711590057) (lf 16711590057)) (node (lf 6510338079) (lf 936856480538820676) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 11879456911) (lf 7379562407478526738462) (lf 11879456911) (lf 11879456911)) (node (lf 1441187619047702576) (lf 90170355646484) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 843815) (lf 3514795)) (node (node (lf 99517413499013) (lf 9150503889449974857772) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827885064449117683724) (lf 1130531062973005892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577880243) (lf 819744752982736926)) (node (node (lf 61026184060967) (lf 117659958689846) (lf 61026184060967) (lf 61026184060967)) (node (lf 7986683991) (lf 107758045659144) (lf 7986683991) (lf 7986683991)) (lf 16712130793) (lf 1116998271643877440))) (node (node (node (lf 42334217707533) (lf 7895981168451274506268) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 107762541953032) (lf 1564843) (lf 1564843)) (lf 15101305041) (lf 3375405)) (node (node (lf 10256777044238822162438) (lf 9372062969021915398174) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111478853765) (lf 91269867290646) (lf 117111478853765) (lf 117111478853765)) (lf 128108608430249) (lf 3211639)) (node (node (lf 8486322024707362447522) (lf 9150404811357684154414) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040730767) (lf 127553751547992) (lf 16040730767) (lf 16040730767)) (lf 139104933028021) (lf 1376419)) (node (node (lf 8781505959783715618958) (lf 9150539929242110165056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348809) (lf 639588118806249484) (lf 53332287348809) (lf 53332287348809)) (lf 9335178535360133824700) (lf 1135023667417153620))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 1144031966183538774) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 35737416605713) (lf 123158187999296) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 76971719704588) (lf 66526426865737) (lf 66526426865737)) (lf 1148555360443678910)) (node (node (lf 112709673787525) (lf 95667980976156) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400987) (lf 16845045768) (lf 1400987) (lf 1400987)) (lf 13060808272824844976162) (lf 3457327)) (node (node (lf 1302683) (lf 963864889532268588) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 130852286480406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117020816129425608) (lf 3416479)) (node (node (lf 11342766245) (lf 7896107279136445759534) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065159822) (lf 138005084799064) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104664330421) (lf 810742501865848876))) (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 116561923440716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056415) (lf 9076590795872761413646) (lf 2056415) (lf 2056415)) (lf 3195139)) (node (node (lf 25840603766799) (lf 7896161312436369653788) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 738675560435449868) (lf 12685058221) (lf 12685058221)) (lf 7315726437) (lf 3178821)) (node (node (lf 1302685) (lf 1144030864859971668) (lf 1302685) (lf 1302685)) (node (lf 5973286921) (lf 91269867700262) (lf 5973286921) (lf 5973286921)) (lf 139104127639757) (lf 963859940119330832)) (node (node (lf 1417261) (lf 136351119769646) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 1130538762373087342) (lf 123709085556937) (lf 123709085556937)) (lf 140204444672231) (lf 954858789453594670))) (node (node (node (lf 2617319431) (lf 7379508356586416799760) (lf 2617319431) (lf 2617319431)) (node (lf 16577388711) (lf 139652204838996) (lf 16577388711) (lf 16577388711)) (node (lf 15101305045) (lf 8560226089090658467876) (lf 15101305045) (lf 15101305045)) (lf 3244303)) (node (node (lf 44533509398543) (lf 94568603549726) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953575607) (lf 1130494775464869902) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 3244369)) (node (node (lf 1351843) (lf 7527136367765052981292) (lf 1351843) (lf 1351843)) (node (lf 127557309112516) (lf 1044931880975925296) (lf 127557309112516) (lf 127557309112516)) (lf 140203773485231) (lf 900809546141335580)) (node (node (lf 130303739076749) (lf 9150593965840568942644) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 792724797103849480) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528440393833) (lf 1008906383028650038))) (node (node (node (lf 1006739467) (lf 136349106503696) (lf 1006739467) (lf 1006739467)) (node (lf 2039977) (lf 130852286586990) (lf 2039977) (lf 2039977)) (node (lf 17114603743) (lf 9076861041537218084932) (lf 17114603743) (lf 17114603743)) (lf 3490079)) (node (node (lf 936845489248256140) (lf 109961766567966) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1614019) (lf 107762541953044) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3342697)) (node (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 1130538759554515012) (lf 114912724033677) (lf 114912724033677)) (lf 68727597867061) (lf 10940039198)) (node (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 7986667543) (lf 1107993268392067080) (lf 7986667543) (lf 7986667543)) (lf 2072827) (lf 963880284506996808)))) (node (node (node (node (lf 1335429) (lf 1135030262339436640) (lf 1335429) (lf 1335429)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 761931) (lf 792710506137124876) (lf 761931) (lf 761931)) (lf 8523849849)) (node (node (lf 95118293049477) (lf 9150404801462079504412) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575925) (lf 138004547862536) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 918833291304992820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 179227241021446) (lf 90170356072484) (lf 179227241021446) (lf 179227241021446)) (lf 1117020816129196200) (lf 3244417)) (node (node (lf 11879653541) (lf 8265060175009817395246) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395977) (lf 1130534363923857512) (lf 53331750395977) (lf 53331750395977)) (lf 9150688575524852891828) (lf 918841537910636588))) (node (node (node (lf 2483134469) (lf 774711504548495376) (lf 2483134469) (lf 2483134469)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 9076861011850404134926) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 9731956871) (lf 9150548916650155622428) (lf 9731956871) (lf 9731956871)) (node (lf 16980091053) (lf 882790748511567884) (lf 16980091053) (lf 16980091053)) (lf 7315693637) (lf 3293509)) (node (node (lf 1286289) (lf 1117015864165466208) (lf 1286289) (lf 1286289)) (node (lf 48933166948361) (lf 1062940781927301158) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590573) (lf 13087408144)) (node (node (lf 59926672416805) (lf 7822284277342989189172) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 882782497342062600) (lf 5839167571) (lf 5839167571)) (lf 140204310421719) (lf 1116988376039227438))) (node (node (node (lf 2617434119) (lf 9150404794865009737744) (lf 2617434119) (lf 2617434119)) (node (lf 1581239) (lf 136353804124246) (lf 1581239) (lf 1581239)) (node (lf 16980353237) (lf 882796792335859750) (lf 16980353237) (lf 16980353237)) (lf 3195157)) (node (node (lf 44533509398537) (lf 95668115193886) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3178841)) (node (node (lf 1351717) (lf 7896107278036934131756) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 1071953478740197424) (lf 1663115) (lf 1663115)) (lf 16040911023) (lf 10940022812)) (node (node (lf 8707655931444491223180) (lf 139650057355316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269653364932) (lf 936845484885409800) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528440295513) (lf 1144014371850010678))) (node (node (node (lf 7453250302387237781643) (lf 86871887822876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558540946620442) (lf 16844488712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2089183) (lf 1108015258624950360) (lf 2089183) (lf 2089183)) (lf 3309861)) (node (node (lf 46731190509587) (lf 117658348077086) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 127553751547924) (lf 46734412161093) (lf 46734412161093)) (lf 13282196222757368004680) (lf 3162479)) (node (node (lf 10847144912192639614982) (lf 138550008840236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132676) (lf 1130531063778312272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104933028083) (lf 94569275613228)) (node (node (lf 131403519221927) (lf 9150485886046581620800) (lf 131403519221927) (lf 131403519221927)) (node (lf 135254830145746) (lf 129749620555784) (lf 135254830145746) (lf 135254830145746)) (lf 2072701) (lf 13691543628)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 97318390276241) (lf 112163608428616) (lf 97318390276241) (lf 97318390276241)) (node (lf 104576584825608356753915930) (lf 9076861010750892507148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523817025)) (node (node (lf 7526974222789667537028) (lf 9150449837458353291292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094074925) (lf 138005084798984) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3391803)) (node (node (lf 14832345229) (lf 12886278208) (lf 14832345229) (lf 14832345229)) (node (lf 5436416069) (lf 1098968479434702884) (lf 5436416069) (lf 5436416069)) (lf 16040960235) (lf 783715955024183312)) (node (node (lf 1044931881915957412) (lf 116559910174766) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12396644407632368042000) (lf 1071986464089030764) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 69827109511255) (lf 13087637548))) (node (node (node (lf 4630814725) (lf 954855489643642896) (lf 4630814725) (lf 4630814725)) (node (lf 16443154597) (lf 139651667968076) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 792723697592205334) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 11745353871) (lf 9371954881531346681884) (lf 11745353871) (lf 11745353871)) (node (lf 4362592303) (lf 1044920335097200652) (lf 4362592303) (lf 4362592303)) (lf 6778560549) (lf 3227975)) (node (node (lf 1581201) (lf 17047027838) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 1098969578946330662) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930598572) (lf 734173611149213724)) (node (node (lf 90673421238059478307651596) (lf 9298023803242437673012) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 882783596853706760) (lf 16309215443) (lf 16309215443)) (lf 140204310192311) (lf 918833290969448500))) (node (node (node (lf 11141234823) (lf 7896107262643771342864) (lf 11141234823) (lf 11141234823)) (node (lf 1581237) (lf 138553498501216) (lf 1581237) (lf 1581237)) (node (lf 16980353181) (lf 9002893910262034235440) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 9731956877) (lf 8264961087021922041886) (lf 9731956877) (lf 9731956877)) (node (lf 17114325151) (lf 1071941932995690510) (lf 17114325151) (lf 17114325151)) (lf 909415) (lf 3318163)) (node (node (lf 99517413531813) (lf 7896125292435443646508) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162573) (lf 107762542116932) (lf 59928820162573) (lf 59928820162573)) (lf 16577896691) (lf 774708756708950046)) (node (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 1098975073886666760) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121032793) (lf 12885426211))) (node (node (node (lf 24740957888523) (lf 11275567132) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548443) (lf 137999849668616) (lf 1548443) (lf 1548443)) (node (lf 6510288977) (lf 9076897093423981297774) (lf 6510288977) (lf 6510288977)) (lf 3227943)) (node (node (lf 30238650327059) (lf 136350046027806) (lf 30238650327059) (lf 30238650327059)) (node (lf 11953940565911115702276) (lf 130852286480404) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1621361843598311496) (lf 3342703)) (node (node (lf 100616656707719) (lf 7896026214343152943150) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854107422429315212) (lf 1130534362313244752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181) (lf 112161461657676)) (node (node (lf 8781505959783715651750) (lf 7896161332227578953792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 1108015258624950280) (lf 53332287348821) (lf 53332287348821)) (lf 1139548161054703804) (lf 1008922875703066708)))) (node (node (node (node (lf 1597579) (lf 1135043456478969976) (lf 1597579) (lf 1597579)) (node (lf 864788446912512144) (lf 136352864600136) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 2056413) (lf 7231916388498450808846) (lf 2056413) (lf 2056413)) (lf 8389402689)) (node (node (lf 7527046286980976582788) (lf 7822338307344378200092) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107741) (lf 85221546557452) (lf 8389107741) (lf 8389107741)) (lf 1990851) (lf 3375425)) (node (node (lf 10551960982613777399830) (lf 954875282463555660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5973352521) (lf 882796796832153638) (lf 5973352521) (lf 5973352521)) (lf 1941613) (lf 900799095143424016)) (node (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 1108015261108060268) (lf 14027432081) (lf 14027432081)) (lf 113039213253971786519593046) (lf 810743601377476654))) (node (node (node (lf 107763146522757) (lf 94567664025616) (lf 107763146522757) (lf 107763146522757)) (node (lf 65424633159703) (lf 9298167936022699835476) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 7674593222366639472676) (lf 6241820749) (lf 6241820749)) (lf 3178765)) (node (node (lf 26939175854093) (lf 1008898686111711262) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228309023) (lf 1130537656284774412) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 3391821)) (node (node (lf 1008911880251736208) (lf 95669054717996) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13960290500) (lf 882802294390292528) (lf 13960290500) (lf 13960290500)) (lf 1135037413527748780) (lf 878297595318222876)) (node (node (lf 97318390243469) (lf 9150503893848021368884) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610181) (lf 5905760264) (lf 64327403610181) (lf 64327403610181)) (lf 9150697582724241866934) (lf 1144013272338382900))) (node (node (node (lf 9740205138888510980100) (lf 9150503874056812068880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2039989) (lf 138555109113976) (lf 2039989) (lf 2039989)) (node (lf 6376054815) (lf 1044942872669519940) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 14026940559) (lf 8265006123018195828766) (lf 14026940559) (lf 14026940559)) (node (lf 12953575601) (lf 91269867290644) (lf 12953575601) (lf 12953575601)) (lf 16040927463) (lf 3195235)) (node (node (lf 125906229502117) (lf 9298077842039919706156) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947084) (lf 1062957274601717828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16309182643) (lf 864780749256523806)) (node (node (lf 61026184060943) (lf 123157516910646) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973401623) (lf 1044942872669356040) (lf 5973401623) (lf 5973401623)) (lf 16712114409) (lf 1135012670153392192))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564827) (lf 138001863180296) (lf 1564827) (lf 1564827)) (lf 123709958095056) (lf 3391789)) (node (node (lf 1269787) (lf 783720904437121068) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 96767425511446) (lf 125907571875973) (lf 125907571875973)) (lf 136904835899593) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 8265006131814288850990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040681615) (lf 138004279394392) (lf 16040681615) (lf 16040681615)) (lf 136905641205973) (lf 1597608)) (node (node (lf 1450033) (lf 9298113881832055013440) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8559928838321111941132) (lf 66526963769431) (lf 66526963769431)) (lf 2089087) (lf 1144030864524427348))))))
set_option maxRecDepth 524288 in
private def p22349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311e695863c8c1b154430646b387b20ca43594c45894e13ca31dc05b036218ec10486d70d19109631a805a87b30f64622832717850e261a58434870b0e1421283888c8b1c0c32246f18dfe1bc24afc1b1095e0d646cf46f78a8619ec34e86f68d2b1c2c34a826e8d9f17c44af43d9988e1b3c1ec440b8786102a61fc1451acd30e6232847e8d9f1b3c61f804118722f0c26e8c4507be0c44359c6b30e0618d46cb46cf98722f0c6bb85c30bba177c6228c4b18920f7c3678d809aef06346bb4d9d8972018a6c9c481061d35de2718d9c87b335dc5e143d587aa106c1ec46a989c21b7a184c2e706111a2605586470d6d0196354870500a60192339c6890ce535de6bb8c4698670b9c01d8d928d9f1acc38186cf08160f0c6194da386960e1a6d0c2051219367e28a85249b3b142428784bd067d36661ed85bc81fb03a407e4ccd83da33326c8c4970932008211fc23f1a7635ac6a8cd510d7535de6bb8c4b0092366435987030c6a36446cdc04900c1366626d830e9b270db41834d779b2613840a48d769b27364c61f4d979b2201826cac4690869364e6c78d91804e30ca6c7c0470dcf1b9c6884d8d8a2a362e26b85429b13135c18743f387e619ea6c3c4e30a113616024830e9b0716842514d818092357a6bfc4811a2935f62708508830305240c04d7b8c6e01726bccd0500b9019635a8d1080c7145c29c400180c600040324d77831a35d612381809ae706342844d7189ba34526b7c6550cc1341668286a89adb00ac6a24d6b828a13740b74d6989b634526b3c1db02d935960a284dd02de0c4411d83db0b7d358e35d8d5102d9358602480630c7a1a7435e8d109abf136c1ee83109abb0f7c1864d5b83de33326acc5d709e9355e0e180609aab350c03046e78d661c0c31a8060838718f434e86e709e506e60e181b90515354e65386b49aa31b5c33c4d4f884a0dba6a6c36d0131352e27a8d49861e33d43704d4783ba05b26a2c4b3077e0bd26a1c63d07e71a7435e830e87e30fc421183f29a830ec41f74d3f8aae131c2514d3d87820bd269dc4db07ce0c4269ccd311a6f012437280611a6b1b5c31d46fd8976177c28646f38cee191e37f86468dbf155c2ed85be8ca31bcc328459f88d20faa243c4870b3e1b7c38286fc995b0b546564d33867612f428345938b560f322c6c34b070514fe2c9848d0b1914ee29f848b0a751a0637c868093ff159c2b489fe9a63134427a4d2f833607aa696c48b0aa534ae34e86e69a531c0c359830e82a7050c01781b302a5349e03480b89a4b01a404c4d23992e0a2c2ae82268b83155c2c745bd8b7a12542e04183829213a40c1436185920d82690c2e7088e112418546938e021a4a68fc1cd03aa067c04b4d1d87da16e268dc069012d34660858105012d345e1878cfb00c534560248cfe9a27005c2514d1189ba0c3a687c05306211bee37986fa9a1b09dc14381ca9a17052427384a29a13321431a4d0788ca0e0a335c05f0cd6341638286368d171bfc3454d0389e605b464286e08d131c0c3444d0199ea1b0a67fc30f19fb017c67dc6b30e0618d267cc19d03e91b2638086c899ef137c2844cf58e061aca679c42108660dc2678c14302a515662f5855899df12ac19582f28ab3156421a4ced89560cb427a406d833a01b405c460b8b0e17e2236c46d0249027e23982d70c15026e04d800b013d33ae1c980d299d3113417c837099cf17a423585b70c1133962f485a10c11338e2c18575094517ee2f482cd08ce182427282a5089617ec28b8628881f119c6704361833a083c0fd435d86ba103c1b04ce18bd20b343054cdf87d218c43314cdd94aa183c52c4cdb940e29643098a5699b3114c2fd451d869a17b423785450c1609f428e46298bce17e42fd85570982128a313c0070c52189a66bc5e90b42182421185608c1b0b543064cd5897a0c0a669c4bf0312142a668c4ad02a50f36168860687970f2c1e68434999f11d409f4ccd8292138c0c5817e9997180449b48a5899a13da369c44d06e918ae31586d30815220642088a500fa2202306c5e90c1933161738cc499930b9c0a3803d0041331e24b8489198b0c2c1cd83089987113421a464f8e0a193a377c7030ddd2b6656c8ad708693306265803d060d1abe36b86ae8ce31c14335462f8c5e19c2037c10b00dd32fe03d807d10fd32f637986d2996b052465a4cbb88920d2c1ce8370996b060427183428cbf32d432f4cb98bd2182a65bc149030532d638586d8996702dc658c19d03f532be22683d0995b17a423785510c1532ae35586438dfe190a375c6ff0dd51c3e37f870e9953179c2fd4ca78e0a1aa2366c6550db519fe383867e8c6318c43664ca58d5e1b5c33746d188161aa438286d099471a3c38086568c0f17a43034ca189ea327e35487050dc532760ce81f6993713842834511891216ea287c50f0912144264cc4e50b75325e0a5814d051532560ce81d08c6718cc32680d299271a8432ac7070ca932460ab82a703951c8e17482eb08691c8639187210041323e1fd83af079132361d783e89917088c644c19d054e0a2a643c669190b1c0c33946878df21a1a341c70b0d05320e1d883d299031a7c63fc70b0cbd199e36e86668e131c2c3844c7d854e073263dc10100f2044c63cc0d310bf1954383864a9083217c4ae807b1081217e03c807f10bd) (ReplayFast.packedGroup 6 0x37862568dec9bb3132c01e830a9b532fdc1918e0700be18d467a8da8989b34d437284f6982f13441948029095a37c20c5c42509ce30bc6268c71031630f46cb8c170c6a33d45fb8c2f008636a66ec830c9b2f2fdc18a831d1bea142a626cc2f17ee365c6f08c1797ee010c6398c171b52313401480609b532fdc0c281bf007205942658da918cd365e5fb8c2f0086365a6f2c2d10c11365e31a8cf517ee0ca46bb4c73804a010c6cb442597ee01246f2842518e231cc70586e1114a175c6374e0f846e059a706c03d0611382e67a8de518e6109463884cd061d380e01284cd019637c60e1805e9bd337845fb4de597ee10946388de1867231ba6a4c4cd1a9110965fb8de918b210940678c6d0192305c36a8c670056379463984d7009235525d0cd290cd11b5625e833b0da910965fb8df118e637a462c84251b923142212ce0318ce31cc26b8bf7084a2e845cf80551bc231340148d149bc300f46f046d580761b52701cc7309ae2fdc0158d14882f0d7c35f84169bc306246f04d4789b2351a212cde918b231cc5fb8c2f0086077c061842519ea191405580671c06305a704c05f07321a5c31c44259c0e2fdc6f48c590186010c2124e0797ee38160138c349c0737946c44e0186a237fe25b82f29bfb0c741874dfb9aaa2fda6f4cdf317ee37a460b80251bf631cc6fbc4d71aa937a65fb8df71bfa008c0148de9189937f66fd8bf71bfa31446ff86351bca01826ffcc7309b237ec67a8de5061d37f66fd8c7317ee33346178de500c218d467a8d889bf72fdc023804318a233346174df9878232926fbc18b18a22fdc0238191189a00a46f286e68df31be431a4de597ee379418e803b18cd37d625e8c669be731bc1938bf69be30c9c6374def804a02f46f74cff89ae012401280cb19fd37965fb831506460c746f24def808637ba6f4c1bf1bd137be67e8d889aa70d441878d5305e537b601781ad19e137ae26481669bd312fc0b24de78ce21b8c2794d95876236526f2cc6d18ce12f436a4de387be0c7c1884ca5896e33c465282f49bc3138c25f818102fe059c34d81649bbf132c0b34ddd84fa07426edc4cb02c937661ef8c6e9baf06fc0b2462b8c561ae21bcc0471ae90dce1b9841d06f1372626e805303ba34726ddc0351b91359e2688321061e1adc67a86970dc236ea385c1f30e1501460288d669bab15bc2514d6586a214d2361c03106aa0e6436286c3194e33d46b24689809a36240ef86889ba7068c2514dd1885210cc1c14d4b8956352a6e7c4930a6937362388124995712bc03380310362020465582f29b97137c25c85089b930f041784dc7897613842ec85089b8b112423f4dc385a20a2a6e0c44b0be936fe261830a9b7b13dc680c6e10df333d468846f18a2e1a7233bcd01073112ce25982f489071be433b84830de136ee1cc84f306a236ea379c1db0de5143627085dd0a1936ee252830680d701ac04b4857909603ec42b4db989020bca27cc34b06e113de27c848109ed36de2618dae9b6b137c2854db388e604926c9c46708fd35966c982f29ac712e42854007800e1a9a695c04b1a553546269816c9a7f12ac2794d399aa235aa698c4b90a0d347663d8d109a07108c21583828de702ac379816c99a3013464fcd1109ba076c63dc6bd0cf605b20f7c1ef0e17139c0bf470788321c1a378c6f10a851c1e20e83828e0b014c6b2470389d23472380c3291a711bfe14e8c7a8df3134c68146d789ae358a36ac2e7193d1b1e1928d308d83010c69546a5808e30fa34ec2e71a7d08fe029823e8c17050c66845fb8bce182a207c5fb081d04460808110823b040c08e4121820604820a8c14302a105560a1815482270404089411582020452087c101021d048e0818122823f040c08f416d828a05b2301c5e50c051976352865c8c7b1a7431e462d8dae18b235dc6d70d751afe37c86c08c9b1be4326468f8e021a3a312c7070c491a6638386be8d231c2c34846978dfe1b1a320c7050c81001e3818006882f1b5420b426f8d3209ba312c69704dd001e31280068c5b18b40034d89809a36226b5c0531ad536061938d8082a712c40a94d1180a63442236c10708d933662f38cd899ab0b9c66a4cd389c6334a075c10901d515862f58560834b052c0d246058bd21812304c5e90c1105fe0a4817e82fb05240be4119820a04620b4c14702d1059e0a3816682c7051c0b14165828e0592182c2e706090c2e173830a8bf3179c2fc45f78bce17da2fac5e70be9089e0a6822687770bac1dd4125820e04922fec5e70bf90c1e173830686070b9c181460d88de1832666c0551999339e1688ce6813f17a404f4cc185ce330264fc367060d07561968c9e839f073c13a81d49b6318644e74c8b80ce02aa619c5170a691b762618c328d370b3c645465b8cb609bc36e869a8cf71a7433d4daf86960dd2681c14503ba340a1f9c4d107e536ae27285170945327e01a8ced193e36aa6a4cd4909e51ace0a486b29b5b037405c4dab895634f26d4c02b00c1369e08d813e9b4b324c16e4d9f828a079c0b6416f828a05ba6b1c1451b12079c6b14d4389a2350a6cbc0bd00bd35de268830e9a6312a42ea8d309aeb009c0304d6787be0c426a3c1451a8d34ae2698c3e989712ac26684f29893032402f4bc389a23522359c4e91ae90f665e1804907b20ca426886b3061d)) (q (ReplayFast.packedGroup 6 0x12bc4af893910f6250437681dd0d5e0bcc17b80f115be29b40c4833115dd1cfe28a810b021233245578a69095e1bdc5548189156e133471d46f783ba136402386f702d9079e13b828703a2042413f810b0f1e079c0a3814f199239443a480210f2e1cfc0d88d57157a2aa40fb81dd0f591cfe210843306ee0a1c082827f15722e5c5af8c4703ee2cbc0ee87a500fe1cfa623c4d7006206245468b8b01920c74024805f188e34fa3cbc277050e07443cb41e784ee0a1c0e881e70f1a1e5e084810b0f2d1e363c68e3d15711e360d681b11625076e3c681df03b62cca3c6c433085210842178ac503ba2b623c2c10b020e34a20f3c78f04ee0a1c0e88433021209fc210810b020e2d2c5568b4f16161e340d9837506ee0b9c010814903ee2c6c3c281e7159234a61cf80b88f1f09dc14381d108660424210810b1a522d2c5568749161606cc3c6837506ee0b9c01081491636054c33484dd00a632140b681070eae0df41cf8ac9014e1c523c6cb0b03660424085878d06ae0d645a08b3f05ce00840a48491060e0cec0cb876e8e932ab45a58277050e07442198109020a10840858147199200841bb8b3f06b212bc018878f0e9201e471f82f30d6229e431e8e449c7f0c7453c4d2984ee0a1c0e88433021209fc210810b1c7e392c69481f51ca633241bb8e5715522a74557804b193e0c745344e57836239643c24e5384fe09dc14381d11c7e34a40fa8e4b08660424210810b1cae06c4729878500420b9c1bb8e598f1a0d6458f81db1595395e5548a9d154e076c0d787849ca709dc14381d11c9606c43ca47978f2e3952728c10902163942694ce4b04ee0a1c0e88e3f086610841be837506fa04240858e5303621e34727835705ce3324591802107b21374029849102a60c1c33483151a51394e1be81090216394c55381af0f1a393c1738e558f2a0082729c37d0212042c0a38cc90042393c3f84e5182ca051c24780208f1b0424085878d0f1e0082727ce4f06ae0d4c5574e4f95620d645aa4e4b84ee0a1c0e88e3f0212042c5978e4b0042393c5af84dd1572051c58981ad020a1cec01784911ca21e34183807b062a34545464e519572051c58981ad086610841ba839f06fa1c5405f8ad29c9f09dc14381d1165e051c5898ab9035a10cc21082ed0da20ddc334878d190a0d545b88e4d89ba014c7264e4b84ee0a1c0e88e3f1c962ae2726cc3f06fa2b4a725cb2f09ba0b9c5af8031151a0324720c31d1a2938fe084810b02920084173848f1c822ae45af80311c7e2c4c0b28189151a2e2c0648e498662391e2688d149c7f0b9c5af84b700622a3418e8e3e9c8b012402f4e419c82355a721cde70c1539060d787969c7f01246cb4d57891e0b9c6ab81b10f2d355e5578aa7095e05940c48a69156e00ac198804909a2355a3c2c10902161e143c180209c7b06bc5534e3b821604246648aaf004629a41988d3709e538e669a8d9a8bf7113c15585fa8c570f743158d5e9c6f08dc0b14e3580fe044a719c2eb07d938c626184c1079d38be2f6851b8a3610d2716c3b107a138ae2bb8585094538a624a84890b1d389e21e8e25853a01e408948e588b611744724e23856217e2702c4571c09387e14882011c3d07f62d4846b0c1107e60fe827d03f138862d4860c9c3f066c0db4e1d88ce386e16a8cb89c3315ac11940eb877203aa70bc2a5195138560d482309c1b11bc6704e05856232a21f4c3af07f60fa26fdc57d0bf10d3e260806280df0d3c056806e8d97112c157846705a232a43048cb90a521b2a108c19d042202cc2a882d503f50c2626183089b530abc6c7c44b0bf1048e15f845f01f6166c091824519f71a4c331417d89ce05f2365c4e50c51197632e86ca99d70ec41f64c718ab2163a21fc41306bd08b61168694822b0a5c21f807f01e20452636c1cb034214d262cc4bf02c5314603e80a704060484675864d0cc92fde023832709ba018467d83108da312dc6f646c1878200d436882f4884b099c283418b97ee3814360842503162fdc1be8c6d0646363c62846c1884a062c5fb837d18da0c8c63886c10c6a33d46888da898a3017c62880cf18b137ce06780009bd313740b64c5198e2062c6668c511b1e1b9c5fb4da9831a31426cbcded019219aa6c7c04917ed31c65fb804917ee38145fb8c71065213446fd4d518b8613da137c4ad005218dc31a8671190a182c0aa8d51052e066c1374c7589a201240148d5498df00a4064866b1bc109be26980471aa209bc0b7470b8d0a07aa137c221057a07ac343826e8d831c2c3604c3588ce1822385cbf7065231c421284df1b2d1b065fb8c35004e10940c5867d1b1e3142259c3c5096519f602a870a83cb12b401484d3008618dc31a8671190a182c0aa86c11aa205bc110829703c2079434a867d036d319e013832f1a79062e0c58c34987b132c7064c2f9a6a016a0c5cbf7004e30bc021818b1be601820c5cdf30c6a33d40c58d1118a1062e6f48c71185e062c62c8c3d18de31d46334d5d862a357263ac4bd17ee030c21284e700860634285833b1b5231b2637cbf7185e062c62c80c3008600ac70a8c7500b618dc6538c6f065e351270acde918e21094709c4bb031a177c67b4e118312059a705c46f0c1137a6617818b18b22fdc6f480c3000234d43728c6f0bae37a427b4e0780760c126fac0c31a29) (q (ReplayFast.packedGroup 6 0x149619786370c6a329c67a8d6d1b022d442ec8b5286af124c29e41e794f20d5c26f805b0972003c008851709462d0c0f38b3f00460cbc6cd835980920cbc31b8635194e33d46b68d5f16a2155c5a943579686079c59f8023155a29e4197835716820d5457182f71b750d5e0f38b3f168629e41978b4f00462ab4143827f084210bc571803f07a20f046cd8637194e319c6dd848106b206240fb835686b3041443a807b106e037c6f78ac886af0d5c72041e780b62ab41438277007a072c0f343578216041c05d80bd01722b220f3ca7900462d0c1ab81e709c6138458d8b5307ba2fda1abca7909720c5417d833b168233fc0318b4e83cf29e4210842f03ce0d946998cd50a760bf62bd83d283cf2d0c5a080cb066a000431c869716822d0c0828429084211dc23f889b12a201fc1cb405b83ce016c5a58aad05fa2cfc53c8b43064e29e401e8b0b004619cc0a942fd80b62d2c0f38023095e29e45718b43065e319c17bc6b10c7a366a0a8c32f1685016e02d81511519082618c8b8082a3016c13b828703a2079c0a88b5f1572008c06482091c922e2a104cb5f063a2d7c0ad8b13097e2bcc10486370c6a329c67a84b31736344459781891c6d056e368866f1a6a0c746cd41519572008c01e878d16262a340a8815b0413150c5c0415b957218dc31a867119ea33c46f08481096a2e2c5cd8b8100920c9c6c0890306222e7c12883db0d51054654680c9007a2c4c01182ff05fa056c31b86350ce233d467881511bc212d41148b8b1736177c5c08d810b1e155c5cf415b862a000202dc1e700b6056c5348a8506ae0bdc3678359041229f425881530ce21b8c2928a8909a20c94279452586a210842178cd50a4a0f4a367c15b00b6079c13b828703a229a41ab82f7150a06c401186cf0412054c291c66d0c86148c374c067017e0202367c43308420bb418c837712990bde0f3815b14d20d5c21984210d9e0bb41ac837705ed1b3e18a820914fa12c419d8a8909a2379c0a942f7862a079c02d815b04ee0a1c0e88a6906ae2a140d8837d14d602fc17b86cf10790d5e54281b104ee0a1c0e88433085210841ba8a8106ae11fc23b89588d9f041443d8a7d14da0bf44aa80f1128204e412f8959080a2572291c37d14d5082e1e08a1882b7056c02d81e70d9e2a7410583271565082e01180c30092017c31b8ca70ce2082c55384b10a45082e084810b1992082a367c02303861a3455b837d15620c8c024805f1a2a18dc24084dd0ce22aa433e81890a471e346788aa68387033c1be8ab082b7016c0f380230192056c29181c30d1a0df4567468d8092129c19484d11be1070e02480c90046070c3468b5b007a2c440a98c2f0cdd1a36064831d05ed070e253832909a2070c639468b9a1231ca339ce390cdd148e219842106ea056c0d881e704ee0a1c0e8895b009203241ab8e4f16da00f460b83d882b7056c0f384b11bda19bc69a85228c770c8c1938b688a870c9c6cd452589be177c699415b80b6079c0ad8525032606c40118277050e0744210842f1612011c31d85fd162e19cc1a883590a862c3428283d319a919ce26f8433084219cc367837704ce34ca339c43308420dd4367463b819206c413b828703a210cc21084bb0bbe150c31d837512b518ee26f8d330a0e2c3418a84af1af20bca2a1c4df06b20d5c5868d3307b114960d8873e82b7063402d84df036209dc14381d10302056c25f8c590496142217bc3591955056e26f818104ee0a1c0e88429085e1acc57d8b191c262c3c1f78b1707c2172412a896480b7016c0f3802302b60bdc10481af096233c433486ef1522075c6c642f783ae2a4428a8a6912be1ba43778d8a841329f401e8a7282b7016c0eb81e700460bdc3c6815b096233c4334866d0dde1a2c10481d70192363455e42f780b6075c0f381090216332417b80c9157a149428a84d70092150c18786bb0de90bde08581091992075c011804905ee18ec292c31d155d0bde08581091992017c31b8639194e1a2c10481b104172abc54f84af18ce2aca0adc0230f1a2a9c06482090d1a34d417b405b83ce056c3c686ed0e92082c53980c900b619cc584405b82b6082c3a48277050e07440f386ed0f1a24240c6805a8a47032401182f680b7008c53980c916222bec022805b099a129c69a86e5065213ca105c4b10e92079c0ad86ed0a2a1e34085810702a619b4375868b0a4a1bdc1ab820b15021e3c535420b8e92079c0ad86ed0a2a1e3425881530cda1bac34585230192082c064878d086610a41c08277050e074441f83a50c3e259a3c7c0df01711d260f3815b0dda1e340118aa714d212c46788669190a1cfc3a48aa9008e351a3a4caa70962008c67886710dc61d240c68ab68e931334279833915651cfe13b828703a2242237bc1df017e0822376cb15157a008c0a9866f1a6a2a4406482f78092016a0adc1e704ee0a1c0e8843302120414210842f021633241bb82f716c62af457b8359036221ec482815b128203c41e8895485ef1084219810b021233241bb81e704ee0a1c0e8851505ee1bb45578a69095e1bdc554817f09c62adc18e80491a911bb60d8890885ef042c0848cc90046056c39f81b105ee29f406486ed163e19ce0ee84d9008e0824339816c8ddb042c0848cc903122d6c26686af1a6e3112357c33916ad0bde0d8810506b2) (ReplayFast.packedGroup 6 0x424082842102162414588814719920dc41a08b5b113225343f2802102ba2bbc4dc80f100ba3414178490580920c8c012887a9137012419180250212042c1aa8b5b19922c4443dcd7f1b2d1fd62b785608fcf05240c6878589720a1421785171b96128c2ef85dd0ac1150e02f8d091a8d058e2b785f882b705540b18a8902b62e3426b804f156e03240128b7d064e34520b1c16302b620f2291caa9166608bc56242fd804a00ac55741638216042413b828702c6072c664805b0972056c13f810701be02e40fb84e319a606242a1850882c7016c0ad804f05fa058c29180c9155e2af40158049063a37da291c15b00b6148c1cd84b9050e09fc3c281f70497138c125478582b6148c02787850fce1fd443d81db04c220c243dc4e302ff06340bf483d886610a41c547f5873e148a3f3c523009e0e7c357c84510a21696100883e8a47016c13b84210a7617e402d84b90a72124c0ad828704fe148c2d286af03ee1e3e2ef8d728d5f042c08383a301711696143815b04fe07ec02d84b90a72124c02785a502fe076c48645a580b6042c08484b90a72126c24e802105fa064c01f452380b612e429c849307c3177c28342fd89721084217836506760c0c29c853b09260bf46994163809e056c02d816314d1092e0c6850a82c729f454884b9050e09fc210842f02c6092c53a81f703ba064c71b8a9514da0f5c1e289968497138c0c4850918b2092c0c0416382c629cc0d68429085e06343598a9914e20fbc54283e1120d058e53981ad15220a1c13f8a7503ee077449f415b809e016c28b85a5065a056c25c80630a6e0d4435781630f1e29a45398a7d035a1b4401785228f1f016c196869d0f1d1e960148025154d1e3e02d84b900c60e6c02d85170972018c29b86af0292137c13b84210a0e17e429b856f0fd2128a0b1c4df0312058a357c4df04ee10a413f84210e7e0e6c28385f90bb218220adc05b0b4a0cb40aa804f156e2a245ad802501921abc0ad8b108d5f2a243578049098a018c1a8832d16b61b8e02f8637194e35fc1794163828e09dc2108e5102c6004471585f88b4b0554027828704ee072c2d286e3156e1abc064878e8f2f012467e8d808f1f0094024805f0c6a191467a863706fa2b3c68a830d00ce02a4242862701f22c0a371c4df00b6145c13b8287039613140a3842904fe1084371878f0c121cfc669839b0a6a17e42b7857d09460044708478f8852137c262851704fe14240c486090e7f0a1c13f855306fa07d2371c4df0b4a013c02d8277050e072c262810b0212051c2ee85090a0e0564010837d07461b8c39745a582aa016c28b8277050e072c26286af02160424664814714fa2a2426f8a850e7e0084251815914da14241e085c30b4a29d402985dd150a18ac54c45a58b862a140c0867d0b4a29ac54c804d0c551cfe085810919922a1426f84c5085210bc0c985090e7e2a641f583dd10091cfe5428a7d084210bc2ec83cf152a0efc3bd46af82160424664869d14fa0c64542469d863a0c9c5ab415582aa0ca40aa83251509070e19886ae82ab1a7402781550386032439f41c382160424664804f155e1e3c0e18abc8f1f042c0848cc9155e1dbe2668c4b0dc233d46c241c38056070c723432d89860cb20e1c1c30dc50556027869d02aa1dbc06486ef161d1dbe63a8aa68e93033c0648ab08e7f009472346f7954e1bbe0248c168dc7030c0648a9c8d3b055454245cf886610a41c0422f80ce02fc3444155809e04240858155045e29a453e8cc914e6378433886e30bae13da117c5d70b9e08bc55745cf8212042c664822f154e00a469b84f6845f3134117432d86ca018a117c0251b3505562eb815483cf079c27384e51675079e5d284e916650756024831082ab12ac26884f503aa1b9469a8a6d028300ac6cd404f809e079c5a3805b168605541968aff0212042c53c8ae3008a03a40a0802105ce0d0c1ef87e682832ab453c8025050e09dc0828147028205240e58b1b032e0de439c822f0edd013e55681e7168e016c5a18155065a2bfc143810904ee0414214810b1c6600840a381410292072c5858b1b005e013c53c819715c6366c39c876f01d208be31b80770c4d05565a181e7168e016c3778b1b02aa2d4c19286730d3a173a0aac673004613a453c833902aa2cfc1178afe865b0c5419683330deb2cfc5a0866f898619ba377c6ef067229e2377c4d30ce6356434ec0230dca34d437a41558d66061c6cd8b0b0c6e329c3388d4505ea05545a883bd045213042ed85c0845f011419c86730046003c214827f007a2c2c5718d750c6e34d433886e502aa08bc5a885cf16a6176c2ab82470d3a16ec28b8cb88b9f133c2e784f48ce712ac2568b3f007a2c2a337c365060d079e556810b0212079c339802105ce2cfc018849b0cde016c25c828704ee2d0c18c86ef03962c2c29c84b706a20bcc358863d0deb366c53c46ef8dda064c28446ed96860b9c59f8429084210bc2ef85dd16a20f3c5a983eb077e0f743fa467396862ab40a38b0b005e09dc14381cb093a079c337805b09721bb418a853906a21bbc5a08a79009219cc065863500bd1bbe18a814716160cec59f84b70ce61a9c17946ed828e09dc14381cb093a12e421085370dd7141c2ef85f88d9f15ec2fc467382922c6c26e8cf500a22bfa337c109021636422a1c2551969)))) (q (q (ReplayFast.packedGroup 6 0x2f4639882510aa18dc077862685ef042c08382f68613042c0848cc902da2e2c5468287037e09dc0e981ad00b62ae4082810709a20ca4024805d017a2b4c17bc0b903ae07b41878c7b165d06b60d681bf81b22dc407181be83bf321c67841bf82da2e2c06c8b71066a2d7c255810502160c2419b81df06a20bdc04a81a7037e2c4c01b863f9bfe1ac43178cf085ef0cdc06c8b71066a2d7c255802305e60bdc54641df89a203645b8833516be12ac082810b012e026c0118039034e2a34589804919e2077c334433580760cd219bc32915190cd61b38d18861305b45c580d916e20cb41b38b5f063603645b8832d06ce2d7c1a8816d17162a3425584d100560c24179432d850e09dc082810b012e026c01c81cc8613012435381df99ea37f20d6c05b01b203945b8416d951a06b406c8b7102da1b545af831d123906b60d6818d165d06b60b6819515e6077c5898b4b01b22dc402381ad0d4e32146a38e4d172d06b606c8b710daa2d7c25b81ac83bf03645b886d516be00ac0c48b2f008e0c74373416d81b22dc402d8ab90216041c0ef8b2f00a613741378d110d7a039433d863d02da075c05c8ad318e62a32137ca8d064e2e020efc433085233346ad838a836301946ff40d9886610a41c680d9070506b66338b80830b12dc01b866b19e103660c28ab903622d2c06c838d03be01545978a8d035a2c4c0148b0503df01dc5c041df886610a4085810703be02e20d8c1ad030a2ae41c6828704ee07fc0e680d708660414210810b0136025401d836e835b0e3421984290706061455c8039020a042c0d68b4b01b206fc04a41ad951a06c459781ad019e35820d8c38d086610a40d88055070506c61c6843308520e0c0c28ab9021600e41c6842108660424664836f01ae34620c2c38d00e206c4569826f035a0c24597805500b606140f7426f951a009406581b114ca03fc589832d17160cdc2568335165e011c701805f18de09ba19ac1b115a601c4085810700aa016c0f68dac83df01540f785ce865b06c45698071065a2cbc666805500090cb618481ad835a2a32184ca8d008e009406581f18df2017a0efc1f1070106c6050838d1ba106b619a8b8082fb1184090417b922a24c430b892e82b70ca45a341558d021a8a0a7c8411051051608280fd820e04fa055c2db027d020637b8ab680eb001403a8a6b14e200b4214842f150a0fb41ef80af10c501d654280a1086610a41c1807514ea29c41ef8429085e0fb45348a79050e09dc04081d703be2a440a7800514d229e4020828704ee02ac07e8a890312072c53981ad028903f653883df00820c9418686b50ce237840c38a728157139c53883df008205f411d80ab061a1ae432880fd14d902ae18a832502b50206002807514ea29c41ef8429085e0fb45348067005a0104040817302f6055405586470d6e0c4c18684d1062a056e6b18a8882ab0f7c5348a79050e09dc0a7c1d1151a06c44b14145865a29f418c8a7107be10a421783ed129e05146ce8342828b0d441b28a7d00620c64374863f0c8633d43558db90621020653883df085210bc1f6802d1086020454483250746261a040c105085210bc1f68a7107be220c016884314d20a1c13b83a3073e334c4c681cb00fe24ea03ac00514f213745348067005a0104379402d810200b405f80c314d100b6002802d14d22a7402a8aa9154a01cc03b8ab280e7009c54f402d81020324535808101922a1404080c9000a015453a84dd028a29c40668a81008200241438277020a10a421783df07da29b4074802d029e19d433c864f0c4e1aec0398075062203d443e831506320ef40e8830914f9053e6a3837d152102060028aad01022b2405e8a788103015453c8b1b15fe00945a1807787be2fda02ec853104a01fc41d404f84be372a002c15b000a2a04024814f009e1d24558815500ba10cc2148381070601dc6b88b23010221ec1ec407782b6001431d8a80800b016c027815502b601742198287021209dc214810b000a0d4403b8749029e0e041c18d9d0396332434e80810c820d5433bcd71163d19066b88aa8829f042408587a519920bf203bc00506a2013c0aa815b00ba016c2198287021209dc214810b14d20d5453e8cc9039601da002c05b009e05540ad805d08660424210810b0cee29a4066814f14e633241b88a7d0b9e36740d380048103062433e4005862e00c41cc86c30d8a00143208080829f19dc0ad843308520e0413b8287029e072c534804f035a016c0aa815b00ba12e4084810b0a2e137c6ce853719e60b9c37582fb1ca91bae13b84210dd519de0ad863b009e056c3a486770092042408587e3154e332417e86e3155d1f8e02480291c1119de0ad804f0cee1d24012804910f519de027815b02aa017402d828704ee19dc0e58049004a1d2425c8cff00be2c5431a85171b3a33d43f1467782b6013c3a4867702b6013c3a4815500ba012408581091992009444c87e51a220c3c6dc8b1e8fcb042c0848cc90fc922660248d788fcb0cfc66947e38a6e33cc3f18d1116111f8e17384df021209dc210810b0292342c01082fb02c6141a03bcd9d070101762198109020a10840858ab715122db401287490646012444d805d035a2c44664837106822d6c44c87e300ee2bbc6bd8ca70c4e03bc178405d956e2a245b687491136012419180250866) (q (ReplayFast.packedGroup 6 0x18d43388c8519e212043528acf01b60d12039c185161500be26984f28007015c00380030a2e00bc0398023005600a40138081071a03bc1b68ae681df0414085809d038e05b45864081800e04140858141013a071c56e4073800e0414085807302f2391c05d80970062025404081a7038e1ac407783d881030d44040814082f3033c723416d868a1b72039c007007600e40bc807306a205b4653808102822c3406786ee82f300e40d3816d0ce2182c72380c3019e2b0c1be83d882db012435a8d7680e7041404d80bb1c8d00be003804900e603fc02f8637194e19c40b6802f06a20da41b68b4119de2cfa0b6c007034e071c3058b0a81ff041408580fe80e701240038105021602ec03980230056025c1b68b3e80e702ec0038105021601cc04b8031012a0d441b68b41034e071c59f8cef16161ac4077c62f0c1501ce05d84d1020a00e458580ef00762cfc33984d11aa5000e02b8007000602ec0398b4f009205b4219842900620e020b6c6731a9103be04d81a701dd01ce05d8007020a033c02484d100e62dd41b480310136008c01c81a7162a03be5d0860a80e7134400381050ede050468c809b004600ec01c81a7161a12b4721400380ae01cc07780031c8d05061b4836d16a9000e0a480070212042c0118003005600a4013816d0d12050402a802105ce2b9a0b6c10502162d8c0b68b14828304140858acb02da2b0a077c057000e041408580ef01ff008c0bc407380ae001c082810b00e6134c07f81411a2a05e60158029167e2c2c0b6c36d02cb071c04e40ff80e6134c02b80ff0283008c68a40ff8282299c0238071000e03fc082810b0b9e0da4018809d01b6071c56b8b150052079402f414189a6011c0ee84831a8d01ce02b8007166601243778b09098a071c01c8169046e2cdc2548d4880af0014016804100ae01540b2814102da01cc5548afd004a134402f863519ea01445934073800a015c02a8165028205b40bc802500e505e6269802d1a2905b60028041005a2d1c55b8b2b171a00942a1416580ae0df4002805700aa00b40b68165156e2cac0128d7082cb015c0b680070a2e001402a8041002e006401682770842134468a830f05fa009435b84c31562059434b84e50c5235941cc416d86460ca45b64165956e2a945548ac1065208fa0aec517002e006413b8421015318a4214827f0c11015e0028041005a015c26883291a2d020625582f280af2c0c0038b47159e2adc0028141045e2e3428b802d0082009402f86350c8a33d40338081098a005c00c8277084234ec02b8b9509ce342c0ae81d70c52145c21984290aa614d41c1839b0b6216bc1cf8857015105760a08041004a017c31a864519150206040802d0f4a05047238005032e05e401680410f4a001c0a0805f0c6a33d431b8671002e2d1c5888ab7159e2c0c3688d97045e34ec5ad84b5171a2e540adc6f117210506194832716f903e65618d89162903be0ad8b47169e133468a40819ba23434016810510720204484887700fe0e7c49040ed86ca330206cc39b070501762918b1a808700e4021405b84fe10a406c8cb9169e2bfc0a184e3029212e4142842f16a6016c26a860107ea2d442b083e70aaa12d42e2805c81b3138c0a48dcb0dda1e1202ec487100e144c251405b89c612e43c74043898a071c0b2403186d23462017c277084214ec29c84c10bf1001e5468b81009200bc5af8031162600dc003831500c2001c017834316be00c458984b7006e0c5413b84210c6e18d46538cf51ada0bd46c08b9b077a2e7c25d85570bb20172018cb8100622bcc004803900b600bc5af8007084210bc1e0834307a2064401880090072016c2108433005e0ddc55c80d916e2041443a891f00f6039441b4031800e00c45c58a8d00920c545798043031235d437c8b2e808700c45c58043097e383a02ecca90b11010e0038b81151a0c540178b5f173635b4358863d028100c601784ed0686001a017c0d916e200bc55c80e3066900be06c8b71000e2a34012804906762e2c26883151aa9001e137802f16be001c00480d916e20a1c13b8107151a00c402a8ad3160a010c05d80e501c62d2c0e88ab9004a31cc03386370c6a33d4076817300ba232c4618201026e2372076c9031bb61e3202ec04100ba189c2428d1480bb03e41864043800e00c4582805515a62a340178b5f008203645b88107066a2ae401280bd18e6019c415871f106a18dc0bb862701ee212a018ca8d005e2d7c06c8b71165e00c456980df066a2c1455c802503dd00c65978a8d005e2d7c06c8b7109ba00c419a8ab9004a02f468a403181b22dc407280e316962ae434586a4805f08245c082ed084210bc57983d10415001e0b68b8b005e2d7c18d81bf157205b45c5805b035a00bc5af80ef03da2b4c03384ab006210842198377050e09dc0828a8d017a0174412871f03a60574579884701e203b417a8043000d07b6085810703d903be0178b5f035a06fc02d816d1716042c08380ef03db02e40f684d106362cbc02982f681df00bc5af816d17162b4c18d81ad037e2ae4084810b0e4202f4546402f835a06fc55c816d17160a1c0848277020a042c1738cc903a600bc0108b81064a1c843a380790f1500be085810919922c4c5468af306120c040b68b8b037e2ae40178143035a016c08284d10652012417b8ad300ce) (ReplayFast.packedGroup 6 0x27b4102885a80eb0b5c6d940738072071c0b4405d86c60dac21a4041805612ac26880610e0218dc31a8ca719ea0bd41fd81d4806f133c2e384f480630e6c2c6402386ca14d2001c00300463742001c00300622a240038a8500ea0c942688081007629f4071805c8063001c011828704fe00c40fd81f5000601d41b48a8501521b546ce8a7314fa069c01b8319194a0f045364031804620f40208031000e10a413f851709ce154c65b82470c110106001802314d62a1453c8a75009601045448325193d01060018a85004629ac53a804b14f201d436a8a7d0632327a018c00300ea001c00480808047000c03a80070046002402080db006101060018023150a29c41ef805514ea1374214842f07da010453c842115020c7c6e48de3047e2a4435e86bb153219ec37284e51ad608ec36f847f152a11dc36385d31252286c54485051495008e0018a8500ea041c06c8d2703ae008c54080b514ea0c7c03940b58046036405a85ce804703640018a8500ea001c082836900620cd404d8023007229f40d38a6d14e60c646fc40d98006035c03a407380a6056a02ec4ab000e0da40828031013600e40d38a731bce016e01b84b719e1015e084810b0ee21dcc0104003800e000c02b805b0d3a024431d405b80ba00940138a9f000e000c02b805d00e600a401584330852016c586836d02ee346202dc0070006015c02e802b00b6041408581c70152027404a836d163e334406b8aca80e700a401581050216024417e8b0d06d2059202ec04900ae000c00381050216017403980d901220da401880db013a02ec0d381c700be18d467a80f9030a2b2c6c48b6281b301cc2e740a98312010a039c05d00b6001c00184b90852145c03985350a6e0d441b4836d034e071c04680a90b1a02d406c80cf164606c40a040d98092061433b40b58216041c0f98055017102a602483d9161a033c371407380ae01740038073086610a4071817680e7041408580970a660252033c0191a25017600280070006015c02e806700e60154024802d00be18d467a80491ae20c3457e83df164d01ce00284b909be145c2198287085209fc03981f50aa60e0c1cd815d0a6901ce00280170972137c00c851709460a1421780a91b9601cc2b085730ade3844686853680e7005c25c84df0032145c2518277084216840398629073614d2054c4330852062468680d91b39019e024802d00be18dc2198429084210bc05a8d15090a135c55e8ad9160e019c31380e915ed01760038003000a02a4024802d00be18d4642805b097202d4125805d03b637a205ac02d000a01546b88d1509ae2cca054c017003212e4143827f0a2e137c251850b0a0e02a42a9807306fa05cc0fa40a9885209fc6724073886610a405a855280b7015c001800700b601cc5a080a901fe05ac002815101dd05ae00380a901fe015c02d8073086610a436e8b3f02d605de06b838282d7001c082810b012e02541a881a7038e2c2c25b863e82a3138425c85dd0a0d03fe01280ff155903be5a980ef018a2b2402a8b1b047e2bfa077cd6916a502a60398b41000e015c02d8049000612e413b842116860cfc17380a9000a00b45568017004a33fc02f8797169e18e45a9851709be1a5c31484770a6a0d441cb40b5816a0e0a054c00700ae016c0248105021603fc1b6809d1a32069c0e380bb1616017c31b86711afe33c2039c00700ae016c0248003097204140858091167e02a41b48031013a02ec0d381c700e502a65a1802b009210a42178005005a017c3cb86350a4a0d645a98c8519ea13843828509163605dc1f685be81230cec337405b862a0c7419186f480af0024002803b00ae2cfc0a88009000a015c01c8b0b000e000c024805b163602a426f809103ae056a054cb1b169e02a436b8ac880b70634359805a80af0024001828704fe015c27180ef02d607ec0bf416b800e03bc0b58009000a00e40118433020a10a406b838106d2026c0d3804900c218dc31a867119ea0c3c24084d719e22c520b5c009000a00ec34e40ef800e000c02b84e300221f9a02bc0570012001401c803b0046001c0018287020a09fc58f8b0900920c740b584df01de024459181f50166033c02f81850c6e069c6538e01013505ae004800500762c7c18e8023166602a426b8df51589015e00480050076000c003816b008e1a7402b80ef0152076c0bc8635190a37a20bcc02300c105b6214827f197103be00480050a2e137c39f85510121015e004800500761a740038003097203bc19f851709be1bac02b415b89ba3472077c16b0046002405480ef1b922b5a077c047018607c2054c28704fe07dc002810b020e173c06d80b88123003c00884b904ee108428b85530152015e29a80910a6d000e003805700060c5436e81c30006015c00383150dba0c745ad408181c600c2001c00300ae2d1c0408b5b0056001c082810b0092056c58881c70072027407783510dc5056e024808116b600ac0038105096e2bbc0ad80bb019e030c5b68acf06d20df404d8b8d034e135c5d08cf082b712dc024802b00be18dc6538d3d16f903be05d80cf00622db2040c0070212041408582e700760db436e809d1a32069c0e380bb162200a40408b2b02920084020805500be2b3c58186370c6a19c467a8cf11b1234ec25a8b8d172a079c0ad4081805202ec023805f0c6e))) (q (ReplayFast.packedGroup 6 0x28420882b7057a08ac48a441183360de40878685045f08bc0f5410f80f2195408784111c4906d603489c502560de4458899f036a066c03c86ab1c4a104408786a102ee2454133863c8d5706d40cd8101052e194c32a86a102ee245450685e50d2a0884115c25113a106d615b82c314190616110865b0309043e14e81010caa19fc312810f045606d2289c2d10a251a9613380ca8d470ed41d982268d370ad40bb468f8ca6195c34a868f1c2906a60d486948d2f183c4e3468b833a3254344c1cd007212fc0b343638aa20d8a340c4bf039d15fe0788e188ae315fc2b882f286eb138c1ba411185321104078811083e70afc0f9467d807a377a118c6570d1e08c2122c0fb08be091467d811e8467328c119467b80d2271233bc01d001e025a33ac2eb05ce0f3a179c54705e501a612b80688ce71184162811e82fb0b140be4671952e17c4547466f8a4228ba335c2b505b908f6234823c8ca30be46574647898a14da0bac17503f115262a4854f09451916459860f116d07ee0fd81f509ce0602267c2ab1bf5055650489a102aa25a2065c17b140d031626789a28183325c32140bd8182032c05e80c51819190e22b81051c0a15cc28b809e8c83114c66c85270ae5133e267897e895b0ee421a44818902268a1bcc379095a25fa31fcce712f112b61028203129106de25681b68c7b175c503463b8406259a31cc2c1058623d2319c1010cb518be216841f07a1189e32982c318fe0d62305c07917f1175e1058a588b4b166c1d7816b88be05aa2a1c5450a85161642f80d48a470a4c291457d9a4e002468d45738bce059404f847309ca07ba2adc30b1bb200ec0e5454d88de32e430485450509150e2a58e2a899b0a9c2c2852f0bed0a7e14f80d88903269430789a0885f0edc2d18573044910562358e1a87bf10bc21483ec80d301a450340cb976a2fe40658c2081832ed45d680c1179d0c36234838086130a0c0e540f388d203ca17bc5411c19036e237814101b632e2034c2db00d10b660bd82a98b56059211ecd0307d905ee17b8a5680d301a42ff825f04b605ea11ac60b1161082e30b8a54837b147c2fb41a5995a296207ec57d035901a612f824914b232b403440f387be0fb2034ca55133e0da407e85a5024e0aa422b811900e20c342a68e050a3e06f410580bb043a06b42c28577088a0414086822904b608dc07980690902149c0d28234837b169407e830d0a9a06b42c285771c0a049c1548457023204140868529038a06f40e3899f046b11141b48229017623c412d823501e60a2c693806705b2029c237854b0c0a16cc266869f05ba09ac4ef8123149103ce0538c23176a306c60c8c1d0b9a175c01480e9008a309c61280f30a1a193c18a86371ae9082e46688c502ab05dc0aa8e1e83d307a420a812081fb092407e41ef8e4618a20c4c60d07b213a40fb40fd861a156c07e85430bf60c2465689e3116e25ac52082b505260b74649812481fb156c186854d01761694105892d03de296440581890a5214bc16a80fd0479082e45882a7061a15342ad85a501de02ec07e8cad052628c410585c68c170a4c4ef8a2f0b9f0ad42e3cda501b116961868a568ab7156c186844506d2295c45882931b4a17ec4b381251479156e2ad88b08b0301ec63c455b854e0c3452b80ef052611141b482dd0d42195406c8a2e8a9b17a42f38a5c8a8732b452e452585260362291c44102250dde20d842b06ed07a60818c7f0d0607a434a435988c20d62289c5ab1c1511de23b899e89e711bc65c44d58c661992267c61d1341133663f88bf096a24a2136c0bb027d078e13681e3048512de1608120896b029c160824a8967387c256c6810cb1121605080748907221406c898e8903349c0048d2488ef029c4784445840a267a112c2250ac110ce404880b094508f61538c89192e089425141e983d208f408e42858b6a0a121efc42b07010f660fb837503f50e6664b8dd305150e5e15c82b511ad0de6102820712790da615b836880ab0154359437580aa06021b5c157032d0da615a897886c70b546584359814e048219dc8a901b2289219bcc8105b90cd62ad84a2861f11bc302430d84be0bda184c20712cd0bf617c83d483df0a9c0ff8205125a267c0ab81ee85ef187452a42f38a9a128a142c5b1094509be656821c8497117c09042478572048211fc39b19d1024e22a82ad01260462117c541013d082e15b82b5134a1a6c4f142098072375a0f9c0fb08be047a0f8c4451c4907be0ce81cc83db0b046284041863601020f3c4d318890796193879682e70d2c0b9416988b205a201bc4a9006d076e10285a483af0ce41bc41d5809630fa0c4c20d0311070e14e818481f3119407c415b8556056a0a8c29f02a1050623781408217112408541bf80a637a20d8c32f1ad900d601a84b2816f11c405b4073898a01ca0d6c4571c4506461668ce11b5618220c4c2d50a9a05d464e4185888638d20c1c4431b4a38d20bfccc10dba072a0bcc4671bc905de148820705b904962208e2481b3110c06c40b785a602dc09241739b6e0dc20b5ccdf023d05a61fb8c8c82cb11cc16b860882bb16041e9415b8afa17da0a8c445022505062a585a70c09042e1a5839d06e903fe02a818281f311241ce847e81df14cc66c40db8a8a128a06cc07b022502d616689ec8153169c6c140819312) (q (ReplayFast.packedGroup 6 0x1c2e18c832714fd1c164b689a70402283a37cc5ed0bd6051c17384cb09451bde5948b451a562b32254c4ab09522d9237ac1af19e103d615c828f04420b7407a869e8de7177428746f18556112c6fd46ef8696330a17ac02b095e0bd2376c41919d500960128c488dd71374687431399ea0c4a361c6c305b91ba62318cea8dcf108c23f46e38dc6216c1c7885c8dc70e541c98a168daf039407083728da7318c2f88c608da32fbc2f88bf28d9f1b3423c46b78892353c23f46b3888e320a19ac34b08e6041c2f381f5013e059429685270a960cd2354c2d50c0d1a9627d833c8d4711d46d346438562190a105c6190415010602480408abb0abc2ae4287850e000c28f827703a1060e14e8182865719ec2db8bdd06562fb225bc29d0225031e05384b6817f02f406180bf018e2ec234bc46907d9033606780cd17550e2e211838a863719ec5ee831b17d91a3e00d800d013119be0a3866e8bfb115c2fe4381884e10c41c046858526044a33dc329063a317a337c14b0399199e194831b17b9193e21d843913e1191628f80028c7f10f421d8439113d107620c841c810f021c010435789120d5a31bc00b001202e22dbcc6906522fa22adc4c30605047e32f811e844717a41118dc289070a9c0af84bb039a0a0c11c447788ee281420289f686ff01ec43c434f869e242c2418900869f0dfc1a7441d883a0e022abc55713fa100c4f74557881210144f54483840620ca23bc3ff07ee27f21c5c42b07150d3e1a7883086ff081c10288fe869f0804417426f88361582120c111046735bc0f940f58582040c07a4231869602341cf86d2845f0b5c24141f5889e11bc28e85f51952338c138854b19710786227822e838b050423781c50a4e14720e2c22b0d0a09c43044197820203c43478110832306b41a78e0482e3130429c4155889e338c2fc411d81e208c4088410f99ee137c69640ff8ad208ca07acc7f0d221a5408e81e1048103a60228864815705c405981f4812708840b14045925a00ce019810f195a098435b403380d218fc13381c5032209bc05585b7035a38142608105021e11bc22b8cad01760114304860504fa0acc2a2854b01d211dc0d68e050982115c1588c270a3e043408c8c19184601c403985cd006605541de83c10126156c60f40e986fe156403340458982115c158810d0aae163c1de811900e603fc23b80339832306c60e8c23176a03a4019804501ea193c31b8061062a0cbc36e8c1e81ff03fc67586a9032d09be087846f015604142f482d10c1232e42da85450b6e0ac422b8c9703dd07160c880ab0b6e043c05d81c504dd06462db810f059a382c08780ab020a115c70281ad098217a415882cd192e155c23785e90e460642320c4c90b1511462288e2c8b6f099c05581310195019e2db8067094507161568457038a3812060c2d7020a17a415880c08c7f049c05541679bd6059c26285f6866b1c8c19a843480cf019c00f80b88aff131c2c8455d8a5e15e42fb4483820e17a464b8640888b157411343698442091615f824486b30404081886c85b3113c1e7408f88a20ab4047811885870b0c1ac410f821e24b211ac2210465078e15286b0821f099c2eb810e838b071408c41d98b460edc1f5419983b209020b1c19b052e1892087ca07026202aa077ca570cde259a062c2af02c502ae0558cad125a031408782af0c761a92062c8b10c7602ec09f857f0c7602ac087806901de271414980c50332120c32b86550d921a844c784430526157c11a844f1342265407885690466323c110863f1335066610282b7018a0a4c2af844f1b4a078a062c2930332120c32a86a1018a08d61548369088a0b720ccc2d9046903be33d899f015615fc0778069040a0da414989df05ba1a7c35086830caa04440cc8a3c81df15fc055810f055203bc0bd4639898a14d2119c299046604422dbc01d002e02e22afc2d70bd2041c64b855f195115fe31d8a068ae716a46a04199889a0af423982d7020e17a404f854100ea02840f5819905161a8c1c4455f8a5215ca240c5b71a810cee14c8111194615fa136c55f0772089a055c92d04c202ac1364253841a05c41678c9c815702dc055424d8036003404b40ab925a2964458899f0156094c087824d0c720d64330865500d21b1451780d905322712126c25311e1078e14c8111067502ae12986b30156337452e40ab890202ec12680ab03c5093603486971391078e322863902020a6466e8a0b14b623cc23083590cc2198c33386930e1a078c12689e083c7179411085990c4a078c30146b384a602ec131813e84a724b4095863d133e1b3c129810f0d660abc0778235840a08d2367c12b140d1b1615780ee8d87324c08846bd86fa373235bc445140d1ace0958cda8d63113c36746ab8ac617da119c0f10465191632288b48d0b02a41bcc45306f1043e31d80bb027e02dc087463b84c224b2208c44f0bf1043e0878966836b0a942fc410f836a02ec087813e86f314b42bc85f48457114c66c85f90a4e14b46ea410f8456043c458422b8c76267a087c069138a267c0da810f059a11bc65c854108ee08ac16088f0821f29640cd81b50c72043c330835911e106d60da8966845f15ec2fa422b8336043c38541b582560de40da822b110a224c0cd82b702ee1a7c03a8683014208ba115c069138a267c0da812b00ea) (ReplayFast.packedGroup 6 0x9401a8b6b00461be4000867d046e2de42ea85c916f613845b740358002008c33e8237006900de2d683ea806b008c265841f085a0f4c01e8cc4805f219c015c393146500961c680230df200ac26f802480570d140764025871a0e02011c02500022474020802b0046009400085ed0bd6051c25f8035005e2d9c27081c0806b17b42f587750946137c1c0402f897e00042f685eb028e00bc0008025005612fc2f485c3126e361c2cc85970e3e2c82017c77f02ba24ca015c023006e00040158043006a12fc01780230002013431785eb0bce177c2c4404d883e10b41eb8b79078a248a021c353124100d6011802500020cf448e402b804600dc2f685e7005618e45b9402b805e008c01b8025000217b42f581470c5e010c2648035009a0f0448d877b005501362f685e70a6a2e0a021c02f0c5e008c0128001008613b419e891b07820f145c34043805e18bc0118037004a00040278043078a246c19e804d0bda179c31c404f800209e420f807106aa046448f8873078a03c45ce83811726013c487404380022e740218abe809b12fc01280010bda17ac0a38b9d157608245a6804d0946138c26f8b311b922e62026c77b077e2e0a020c023067900be0118037004a0004575802f067e2462017c00106a60d5457a8043154500ae35284a28047008c26485eb0bce18bc11b85908047017c268802f004a12a4015802309ea1b8467a8051160100ae017842d083e0f3c02f802b004a0004020804d077e2a5a02fc02b16ba00bc01280010c5e2bc41e0804d8686246a01ac4c9031d00be026802b004a2dfc5ac8b8909a200bc5c3805f15da17ac21685e9084e1c0c59480650069017e0178b8716b22dfc25580250b862bb46508034805f176c017404d80562dfc02f8b850b96136c012837d009a1aec372807309de129c0c3404d804a35dc0268acc830f2b545b0804d1a9501ce01280010bda179c2f48043098a14d465d839b144628843088a1c80bf00ac01285e90c020d0c511402b81da01cc25f80250002107c216818b038e063c1e7802b16b22e1c57684db009217a41e280350d4e33d418889270b2e2492015c18b00e600941ee8d810d6a1ae46538cbd005617240d8840b15d100ae039818b01da16540e384bf031e360435a8ca7004a2d9401583c115f100ae01582f505e2061c1a8805e838f12fc00085ed0bd6051c0e3418b81da12fc00085ed0bd6051c0c581c789f607063bf84a2831700940c585eb084e17a42168b6709c21c0c39f8b20831712fc0008d7d085a107c25f818f079e00045c48ba9077e248a0c3c42d083e0f3c21383eb173a2d845c181870315063e2f585e70c5e1622076c02500022472039c4bf00e6017c0e0839b14f612fc012800105120a046da8cd3152629dc0fb81dd131101ce54784bf0002109c20f842d14fe12bc0398a9701da142427083cf150e0fac54d8187877e17241ee8a3a81db2a5c53f84bf0bda17ac20f85e7085a051c0768a9b09c2128c1e78a870ce20efc3fe40ed952e29fc012855501da29ba0aec4fb094503b62e18a97006a0f1435686fb0ce215b2039ca7f097e00942f585e714de18bc54385890b86176454d83dd0d81017e2f685e70a69009618a8025187a1c2a01bc0010862107c1b8804306dd009601283150002143c00080370cfa1c2a01bc41f085a0572012c7210652191a000c1870e8e000453b8025164201045944025807a000453b818f163a1d1c0c98049004a0d1459280cf1acd00960008a77004a009c570402580021d1c0c78b1d14ee00f40c985eb083e179c2168025017603240618aab158e0d9c6928dd906d6071c1e98b310c82129c380402580021d1c0c78a7716520ca402486f9032617ac2f381e500be1a3459e8d35166213943728365166a1b1c1ab88a516720dac01b400184ce1d1c00080250dc232146b5823b19ea2a1c2f48053064a357c3758d99153500960008747004a170c01785d1152d00be2f585e7077900963a384f70002009453f874709a60c5427884a7151e03b45418333150d0096000874709a612ac0128a970ba213c2012c0010e8e134c2f585e7046e1c3432040018e8e0004194804707e5008e5b285d516b100063a383290e8e17ac2f38001046e19042e18dbc80031d1c0008d01095200ba000c747031e00040238d4315ca075c5a24001808e1d1c0c98d47004600945bb80cf008e351c269816f047617a40398ba7000218d469a8cf50dca1bac27b83db0b8616f2039c6f90b2a13aa01bc5c30c81009601187470df2011c2f585e709ca350c012862b0dee079c01b836d0e9201cc29e8abe8e9317ac2f38b9d0a7b3544320436d899617b42f3823702ae2e7455f836d0a791bde3a38047178518ae6f98b7a877b08dc32040238e8e011c5e180471a8e1be426587470326063c2f685eb0bce079c01184e517320d945c2853d0d8e0dac5d185db0c81008e0f38d2b099617b42f383bd0046062a1dec0370df200f402385eb0bce13ac663837d077a2b6c11b86410dee170c31547478e92064c5458b2d031e2d243a38b6f019e35c40138af08e8f37246688747171d1d260c987218e422a2a3a3c37d15a11cfe2f585e90b7216ec1ed823b0e3d1c861938b7e8e3f34e437541c18bda179c0e04647864a2a1a0e0c1c10c8d1c362e18ced150d1c062e187008e171c2c543831d16b1))))) (q (q (q (ReplayFast.packedGroup 6 0x61614b85e5020608b43a587a70f8a1fac0cd8184845b040c14b85e5028e103c3d087c30e86066c08a807f01e2194c1168c00881f040c14b85e5028e0884205873d0f460444078807f0353194c60081a91805102e1108103052e17940cd81630d2a198432982c3022204dc38843f3800a0b2416682cb0f3a1e1c3ab87830f221cec088865318fe0b0c09b8714879f1e6430a879280470f3c00288130ac6008c166827107e617e422786150f7e15a43ff43f38ac61ee42b484110fed001609d8265000a17a420583f3101a183c408440b800a099409d85e70bd2208c40f8615101d0fce30d861110410b863ca88170a421fba002c2e102960534145813700090f8609b8718800b003c00b801d020a025400243db82960534150866f0c8a0a2a1e7c7bb1026159c40b43c38a660abc337433b879e205a189c2070f2903d609d83c3102e1eec09c812d0ece1f641e785e3066632b439683130f5604cc11080f50e9e0cec07d87f9077a200a1ebc221067503d610280f4879f184c40d43c382660f0c3dd43c9801e007404a86c50ced0f1624e84910d6207841578538878703e43a782550f92112c1e18da90ac615ec11a87f88787099c24e84910a7207842fa8563046a1de21e0c13b0fb10efe2bd8c82877b11ac2b9432b820a179c1588c96819b02fc3ef861b0fb902fe30f8621103d02f62d9836e812f02f405f80cd177203245fd404d809a010419540138026002404b403188d200c21cdc3fb0b490db64e9861f0c3a277c4f28313811222344e9818f13ba236409c884d062612d41b643138cc2195429280f913ad063e2d483f081170e7c6d740898112022c4f3811788ae063a045c13113a604cc30f89de811304cc4ef813113a6022430f89e6811304cc4ef8071077a236409889d30112213422e861913d2022c4a28cad12f60e6c063408b8262274c09989df0c42279430c89e9022e1f240a08334811304c44e9813313be0224045861f13ce035c0718619035a38144f484c1062614e21dec13313be04c44e987c90c32187c4f4864313cd0e6e09889d30266277c330867f1c3e147c30f8e0513cd0e661228608870f16cc2d782368707117406341b780f206dc71343818b5215bc0b7836f88d618121b6ccad12f505c622b8e05035a0cd40b8436b88960d761d08c3886af0aac2fc41df88ce112c30482451971070622080f1038105be2a58545046d011e014804703be05ba1aac917126e184c49a4353808a1ca21a6cd030b3d0cf649689170c3e24d219ac2af018a15746548529046d09162728ca90a2e0912199c5ab02f10ca62318d40823f117408f8478862711bc1a68545070d088e2df82230b710046008833482ab00440aa41c5802207120fac01103e908ae008822a862300442a442f380220bca17ac0110ae10bc6008854281b7004406d42eb80221532174c01107310a1600882848153004405442e7802238aa16cc0110d950a260088ce284b300442074245802218a211bc011094500860088020841311ac2d48604810f058c3504085862619a202fc011010a021a01ac3a3068d004602f8011006a08220eec2d119710196164820f1939006663b8c5303ba316a008c019101600d403280111c19019640a861510390006144800080bf0064405401f81ba035c002400180020732008c01105ce0cfc03240118032202c01a820902621d4412280bb00ca0e6c00f8011012e096401a87f106fa154423785e900f6205411b812b00bd08de00c880b17fa2a7411b8722850313540904259903a006440586150c321f6c40a82630efd0916032824507461cba122c2e7067d016e107805a846f186c20287fb089e206202fc0650746017c39742098fb6188440a41e78d9e04420f2c2af1951075e16b81fc838f197c23c41c1822219741e441b588aa022c08c41b188ae038c0c7c2b10231062e2df8608830f114c267415d8d7e0d72039c2210b36091201ac065006a1dfa019c44b18710066019846500320ba400f806507420e0c0398cad025a02e2039c0650742119423f844b00e62062019c03305ce0e9419f87e881db112c6c94073903a184c09d87da80cb00cc3f4405f8ed2029c3d6405b859233e2028c4b10de9013e0d7805a80670c5424b848f05ce00cc026850b05ce123c019804d092e0c54212404d864e19ea020c319064a2f7a019c315092e123c173803300a2199c1f08bec8067013424d8497091e127c019804107fa10ca020c04f00be01043fd405f809e019402f87fa80cb126c247806480bf0b9c17582d8809f2fcc02783c5177900ce40282eb0b3e0134027805100be0b9c3338bed00e603b418a848f092e142c28385a902ba0e7c019415d903a186430887db10320a9422985f881db1fec17787f080e7123c02882e709360bac02083cf089e019629a86d11031014618c804f85ce0c54247849717ba0c945ef84250a1500ce019872a809b0b9c3858051009a0c641938a7d009d0146173870b00a2017c027c2e905d6013a02fc2e700be2f7418b8be880bf0c8c173831d18b90146173869d1509013e23e847b0869013619382e706320c7c5ed4043842e055c0e74041889a19d201ac2e70a0a0d0a012c489092614e2011c44b036900060208025006a2dac00080230cfa107c216823716f20f4c57583c30bce17a45218259148e291430989fa8083) (ReplayFast.packedGroup 6 0x19c022809d8c22206a04ac41f0842325a033c13b043900763d5821d05c601dc2508491093a126404e8067001e007415180950e5a0e6c3ca849d0922051c1df8737014e2b0c54e81b30a6e001a1dfc079153a029c3b342a3820a0a8c03b439b800a1cb21ccc4df1a650cee1d986ee8657113c1674313856217f2167c4bb097217d215fc46b090107c615f81f080830c9c02040ab859e02aa175c44706b909e622783be81130224446400184f200020cbc29d032d07be2f381ee85cb12e424140ab842602aa165c2af0abd0b0e16882ea854b11ac1c386088537185449b429788d6051615282cd028905361d88696828b0e646704107840606aa03bc14b029a17a4166828a80af0cec3ec401985720cdc0f94017855e074a002c0770176179c0078017000a0abc00c832b192e041c0a283db03fe0a6c10a820f0d8a015c14b87770eaa1ce407ac07b0355006605d801905be0b0c09883c880330b2c00282af00ee02ec04e86c500320b3416a8353052e03d403887d90ece1eac0c2c205035503d600282af013a02ec03b8019059a0b9200cc0050d8a0abc04e80770176179c00780170656325c09f83c9005a09841a980190eee1d5439c820f052e01ec0d58056800b02ec007801d01ea0254195818505be00120c2c0f5030a01dc02280bb001e0074189809481eb02ec07a839b016e08740c2c1850ef90e6e03b80bb01ea0b92189c32b043a0b540a442e5822e04fa165c29b029305243ec429b80ee02ec1a941ed88ba07b20c5c29901b101de0998077078103d617282c280ef03d414d8cad01760b6c07a818b0d8a087403b877c831702ec0c5874f05260f2400c85c70fdd0b1e2c0852481eb1bc407a40198296051c0ff82c300320abc0e542c38296051c15281cb00090a6e40d861710250a5e1c987ee83570e0c05384d483530454092418b85720adc0968758822b097c07a40cd82021a7c35086950caa06ac25b40238046099c40940bf84020b7204ec1070199008e1288115013a062c05f802309321b7c12d81a883e303ec1cd41a982720a5c31088010f8e166c07d807318760ffc3dc41158b86008c24884a104a2096c2c78499094233ac08a83f0813b062c2e180bf0046001424884a10ebe094412d81390f821ed42c787d500e61f4c04e846b19d5062e09480bf830a1cb2011c185004602fc094812d0e5102fe05f8621031502fe0118267030a04a439840238316099c0c2825104b6204c05f81f1035a008c31087b88047008c0d482978c421d920d4c22100e606a4310874c835303fc0d4844f07a60ec4310880083e304cc09c87190e361c4c388822100e603fc39386b30e4902fe05f813903e108b6100818282c70adc0c140bf817e058a0f8c61d0e6506a631087f68317099c0c280050fba1c74094875f04a2096c09787c10f6a1d14110807301fe1f4c3e883b10dda0f4a0c2c26700ed052630c881a824b205c30e8812819b17a416b8c9680ef096c12880bb000a126425080cd00ee1f743da87c10e8a088407f87d1024a04fc3ea86150fc20b5c2398ceb031504963e087b50fba04b43af80730dd21f4a03bc0bb001e007406680950e9e1e540a48147040e01e46078bad1812302c602802900ed033609981250199058e30e880e824b011408cc621102503361288005024e04cc05d8491001e128400e87dd0f6a1f043ea875f00e61f4c066858b0b1e0ac422b8e0508a2353408c40cd835a033208ac46b0b75027630a87e0804718843e340198fb20c4c396400584ae001416387c9013a17bc011800505920b1c166849d093212442508553022a16ec2c5881b0f56052400c85991025045604e8005059a206c07a849d0932124425086110865027600282cb013a09843aa409d800a0b3404e82610f01027600282c9002e007416581370172040c16382b3024a045409d8131035202740b182c30e6218543944163844217943308163079d04560818137024a00141648017003a0b2c05c82c7001e04c404a81a9022a1e2438d81850e8506a6007801d012a1e1c38c8741030b080c053860a822b04dc2f28103000a0acc11081150cc20b0c399871503c6102c3924115800a0b1c159811502c6078c1f94125800a0b2400e85e5058e0acc00781470f061ec43cf87a10e2e0a5c110818503c604c43d3873d012a049403c80f10351061616487af0c2a04ec3d441158f9a1e6c04987bc813b1f2c30a87c68047001416482c7059a0b2c159809d00461e6c41187bd0ed61f343d8819b0bca0a5c08182210c4a198416181370e65008e011800505920b1c16682b30bc6045408181850f7e1e743e787b30536066c11086250cc20e0c09b8734830b184401141158046001416682cb0c221db2011c09d004603d400282c9058e0b3416582b30f2620443b287c70f521ee4407819b04420a6c08185e50d2a194c08a81310e9904560f881370e51027601180f50ac6001416482c7059a0b2c159827103c617e40d68453013a1e4c40887c70f521ee43a683590fee1fb42f2822103360a5c32d8114813b158c01181ad001e007400282710bf2114c04e81e305920b1c16682cb05660fcc0c287bf0f9e1db43d987f30ea61ffc14b82210206066c08a807f01e2194c5508694830b116c0c2875b0f3e1edc0f683e0830b179414b81850ec21d8c3ae87590e6e0454110819b0c65)) (q (ReplayFast.packedGroup 6 0x6e2230c3c502b5116e0b8836e81330e4c45140678132019a1f0c2af08360edc2fc83e1195111564fa807b112d114634b841b029510ae08484ac85c31a5c1db842b013e0b5c35e82e0862717842bf834286170d1419f84bd06150b86186833f05c20d120dcc5e903720b5410f415588ae0ab4054854b06260f140aa814488930814467443f840a269a219c3930c3e28d2218c431136a28542b589fc886327fc4db8565135d10a61c989f2884f115c2d6814a883f14c4295801688230edc64c438184fa057c1c081ca87730ee434b440f89f613fc00b440b8b5a0fc21f9c38b0d2d0f86297858e87b7291c2018a22879f21a430d8866877f23e430d88f686070314130892a85d304c4062c2e901f20312174ca03018a0a5443182e9195a294c51583030c2e293a181ccad14a60aec22586f1138604cc45685250ca6195463f86a1025a23bc0be80a1074a07fc49583030296153c0ba43a5851e0b7219ac2af0d610ba650180c510c60e94515899d056e04cc45682930b8d003615886b1001904562ae8056818b218c02283c1052a218c0628cad074a280c31088ad149e04544b18e270caa144c350869b13b90456362855d077e0b5c04e40c5852a218c06283071406049419a40c5852a115c4318a030c42293c17480c502290ba609388ef074a26740d5822780e2045a08ac2d5056204142f380fd022a06b4702856f0af2009407082e90b26089c3478116822b0ac40d68379022a15bc1e740c58aba052c06283cf81c2169c35443c98b4203821e2c52f0a52005a1e0ca030c32294a1dfc99d115a28ac07a88ee874f280c19ac621149d0a5614a8a5086070e9c4b14295860604ec19a8863074a0a52188c99d0406258a181ca4906220f041814311862229221d3c20714050e964ce820514050a5614a8a5082270a6408940f5872603d214ac3bf02760a5419accad06690a5614a8335874e280a14ac3c5077e218c50183a5115a03e41998335052a28ac6d2829e878b04cc1dfc3bf008a218a19ac2b706690efe30f8863077e0f041818044878735bc71343c184c624aa1dfc31114010eee313829e80fb0eec03e807b10f90eee4ab807911410e9e3098a52874b1874527439b80f6034a1c3c449074e364a1c0c25d043d0d4e26a817c81a7029c06986490c9631fc34c843f018d0cd615a89768623187c5014307872628aa181c61b149d0bd628f807e8333198433186250d260662179c2af02790bc62ae809d88de18242d0809c85a70b4c65942e78282052a171c3b7002d0b8625e816e85bf0dbc05e80fe85b305541f5427788d609c413b8cb91c5e06a2161c46b0762113c2f385f51952160c13882770352146c65c42a58606156c26385f684df131c181423f889e00742fa4147828e09bc0b742258b5a168c00b41b1873e368a0b6c34b047d05161db822481ff17a465c816d04e2019c21a80998a3232a200dc22101fd003623784570bce041409281ad1c0a05040a5856f0af205140b78147086a0eec00d800d022e02640d880d707090a8e22b8288852f0b5c2364005889e0012144c46f00090a16181855b098e17d212cc27f04ee04f2122c2d5027908de225847e838315a40e0422b88c2180a0fac5a90b3d07be168813c83bf112c0e28ca90bea09c415584c70b8230d20e2c3650ab505162608519002d001600281448367001414b41a9800a0a920b7c00502dd05c6002838682ab0014122414b800a0cd20a4c00502e1051e0028380827b00140ef405f800a017a008c005002104d60028154824b00140e24119800a07d208ac00504550396002831081c3001417940db800a0bd2054c00505e1027600280da812b00141614077800a0a12033c00503dd015e00280a8804700141734021800a0b6200ec005051100660028258802f001411b4007804200163be8267000e001408c400784c21df2002c017000a001c09a872c800f001c3be8023002e0f0c0a3814b055e072c09c8676802f045404e400f851e0062003c01d093a1244003800f0a6a14dc10c80f90249003e00e85e7002e003c033813900ad019e16f82e3192d015e24e8499092212840a4400f802e003c00e80dd01ca127424c84291b46154c109877c802f11bc00e80dd01ca1634007c007012a007424e8491001e14e4183830b078a08641758118800f015c00e80e1000e022c2108453024a019c1718076800f015c04a8491001e0c2c00b844f000d005e02b8017000f001c09240179c2e005a02bc095003a124400783a51a4203846d78057060d02560d9801d027a1b5c00b82df05c6025470b4017803a038400b81ff03520a8a00bc14b028e005a151ce050fb2127424c849109421fbc1518cad0293052421942a38f560adc3ca81830e9d04663ec8119054506a609c801c827b06cc00e86d7000e06a40924007803a0b8c10c813d05c2019c003807680cf019c1514125893a126424884a1024906ce00e80e5003a06cc10b877c8547124424e8499094210ca092c125086506ce00e80e1093a12440d9853880ff01fc25981c28367127424884f908a614da02bc2eb0615007602b839b003a019a02bc057003b32b400e405786a60e6c02b401d803a06cc1cd81a983521f620d9c01d07360d4c092c8170c3e1f6200ec01d042a1df202bc13b00ad027609d81250fb1019e04e8816803b0e6c40b801d0e5a) (q (ReplayFast.packedGroup 6 0xabc52a8a59012a122424584cd026a27140e08a3c886718f4656896702ce1036116899e87f704bc45842338466070a0e0c3af07f6070209ec2ab02790e6e2ce8368810f0adc1108087017d0c6e100800e854f110c342404180820c6a141c4430735043e206828080870a9c10b81571922010c1368283021d02fe14882b7017d10c64e58615139d10be6568972885b22e430d88ba884f32b40524421840a21a2208c0550d5d0f8606e807483c727040f189ca835306a44f943df995a00da1b0c8950c4222e21a6c94b0c4225b219dc44f1c620b0a196c3b70fe90c0e4b8861912950bfe30c886a85770aec47e42cd88ae3814012815e8593238430c88fa856723dc31088e0855b274c31089e4806f11d401b820b0c422982150c1c3071e1b3a14ec61b14650a2e4b7861b12d9093622b81b284730e8c11e42158ade005a107c38f1445015602a802d817600b2104c4b9193507d62f5833a8197055406541db817a336a0e9c0010605000e05d8002819b0a7406641b7853a06da0ddc43d08f100462278010835318845194005870a0014272834c82ff0adc15c88d082cf0adc15c88ce82bf0aac01185f881eb18844d340658bf626ca02dc0230bed01564c08203129500b60ed8207127d00ae234842718e1000607a8001107100166e88004802b33040bf81cc800b11a41c287071a060822000c02b000a0acc01680f50002093c1f8805500ca32b40b340018592083c0ce82a106c2016c273800104ae093c0fd83f1002a11141ef828a805b00ac002820f00060b240ce82a104ae093c0fa8696800b0acc07a80050d8a00b2002c0f5005600140af40a5814a269a0d0c2ff07e1057e706815e800b00ac159800504c204ac31b837d08d204c41c082570d2e33ac28786e307c20c1431f804d143e0b841df81a10149043e2608238800b001401582b304c2372c08782a104c211a416686091b8e17dc01641a1880a071a0b3c3f108221a5a0afc2b3053503d6130802a800b11a4015800505660a8423a813104ae08f41d5869719d60d0c1f082ac814b186c4d440a3814a028c3164005856600ac10a829b08d200ac095800503fe0acc16686090a8a05c4098815f049a03d467382cd0bd20a840d984cd0842348a0afc02b042a0a840d4816102be059c0d041a980560a840e9852f03430acc0ff802b025603d2002c02b03fe0acc15081a1037611a409580050aa6139409880f51952106c1f54005805609f40d0812b03fe0acc0d48131000a133407ac3bf065a186c45d89a901ea28d2196ca33134e03d445c42e19486186c5224005805611a410a82b3005a0014170429b853624ca016c9330c3624d2001c003005a147c19644278bce113c6ca440f887610e451443a589721a021c0c345067e12f467b42ad9bb20ab46df8d1e8627123428842ff876e16ea0e8c68903a10ace132802a800317ac20f8000855b00ec17f826c852f12246e7427f891a1254285426d98da073a0e3c45d038e0e0a104ce2f0aa507d6216826d0515079e1c9899083b310f420181e680cf0ae41028480805700ac03381b990a20596310886680cf00ac03388510c3221ac0a3c1fd04f608242d4814680cf214430f8868805700ac362806702ab07640a4c6210c3e297a05ec42f0c32187c531406780561b14033818f085d019e01586c50c32187c53181d71c4207f447c89a904fe0acc1028383037231fc4e6869f074900ae01583b100ce052401b81d908d60abc22782c30bf214a400e82d901790526033802b07620cd40fa842e80cf00ac31086190c3e019c5308a5f055e113c16185f90a52007405ac54b0179019e30f861900560cd453181d700ce0554241406783ae0524241402b805610a43278067016a00dc0ec8cad099a059423688e1070211ca05ac25f00cf00ac05a803719ce076403389b3141e27ec44a801b13a5019e1f085e908d204141568457035a10d4714806707e90766507861b142102d614b802b0c9e10a405a8451085d02d62d481fd041209ec0a382090a8a07f42d48cad08d2109c05a81d9081e0c4a217ca130c222842213c9fb11c211cc201838188ba071a14bc02b08520e0401b829705c30f8434b4297813e0a5c1be853f08620b842ab8c6a870300ac1c0861108a228421c0c1d7142500de5098615141d00ae31086190c3e109c2308155005611a42178483006d055630f86190c420e0452f8a6102aa06b470280bd0a52008a1c0c61f0c3211ec21782a70c3e32b407e81fd041226a447c843302de0614038838088c3118452f8a61099a0592230c469085e075c01bca63099e118420d803688f703f453144278c3e1864310847b084e123c015ca33005623dc45c8a6100f632b40c289a6891f120c531845188161142241ccad0b5207f4104827b0906051e2ae814705cd120e45d89a9146a23e410280f4884f11ec30c8621084e272c47b8a61051e0ae4656843f134e120619b8382884f11ec30f86190292298c21383f0829332b40a081fd04120acc2a281491352273447c820507060a3c19b447b8c3e18643108127016e11ec67381d702ca279452189cb14be22e42978235055e1aaa23dc9cf148e22f44d5828f0222081415b8da482cb027c0b285af02dd11ce4c0838311c111b6507840513f506e6234842f0b520dbc304827d04f60a9c0a0816f083e057c1c08c7d04ba) (ReplayFast.packedGroup 6 0x7a44634127811221bc093800f04be2222080c8cf12f607d41208996812704444ed831b12c1015e149816711da08bc36188d2806b11d402b89d3006a095401b403580ae274c097889502aa11641688513141e0ffc23780950c1212242458249136607044fd823f065601dc26189f3006a0bf44f682a11295015e0978895020226040aa82bd025223840f980fb0cc2198c318806500ae284c2f2859d02d227ec2fd83351366024c4a540578cc2195402b89f3022a0cea032c1f30cc618c407d8459141e166c1f4807300ca27ea02bc057030e27ec08889b282ab05541c4c47504ce0cf21bbc25f13650a8621e82a0833307cc07d8103051e003c110819886df07cc63f869f017d0d664fd81d913650cb64f9838f13d900c61dc8030861b291c07889ce834b0e3c519406f80de069217ec2af089e085208ec299023900de01b863c8213113408442fb85720c32118c0af0461020e2d1832c804708a4011406f810601ba0ccc2bd033103fe07f860485f30be4089807106b20bf426082fa86b30bf432883b30b150d461fb83ff148500ae1a5802a8677070c4a54007873e001a186c2c505822612180c34b085600c204ec6b104e20272117c22f119d02762bd8119013a0bfe26183d4829f22040a742fb86ee32ba17ac2f907520cfa093c127110d05ce0128d30821304241da817285e303f409f4149878612d20a3c149028e22ba153c42308320f4a101ca1f0c3628820dbc1b7037507865fa83e7177d06861038908802f13f42818016815b06841f64007889a0d2c05780ad00be078400341738bd211bc1c441658816142a011c2570045057e0af8a43081228620afc4050806287a0a2c2031a5d008e12f802280630e7c018405b86960e7c186402383ea00bc1d38475019600dc159815f02e6188409788b902ca06a405a805b0a3e01fc1a684cd0a520f14011814480b70aac28e805a82e70b0401b8475019617ec4fd8a0f08721014097889502ca06a405a817303860a9c1a6417388ba194c32a8c7f0db6048423c80a1071e08e44f6416588ea032c0b9803682bf11d409f8001069a0acc01b84750196115c70282f102be0592178c4750196381422b8001069a00dc428815f83da06a429380b502bd0a9e26682f1072e0dba109c08d039d00c6018833f015e02b4109423188d20a9a117c8e10402231a08fc3f7023d07d60fa8972823f03ec08f421385f6001a0fac25f04ae03d607a8980836f1b34713402f836e00bc09589b2837b097c06541b7805e04ac12d891682b716744e9414987ee0ffc455414787fe10144534127840221fa017c129005e051c07a402f828e00bc054c621139500be0a3816502920aac0a382db0152074c0ad85fb024e1884207845905b606a4521802f117214941fb86ce815305240a38621024e081415582db006e0d3445c809f036e02a40de415b845e00da0a4c149028f051c0fa825f0c3204544e74147828e21140a381f51092049c41382ab107e0bfc117815b05ea21720a3c1f5028e25cc093888705b610f411880c508b224fc71386550db6133c2fd8453132e079c109423183ae18644d5414784be051c12f89431c4e195435080be84270fdc23c41b7833606da0fac25f036b187c4e64147824e2222021c63b0085021e11881f5083d010e50389c50162076c1f080b10196076c02181ff010e23cc19d82b90162003c52681fd028e09c40da88b4810f02c406581db0a260c0410b821311e2040c2f180868677144c4f0430181620cf2108c0b103b5082e5f583250b6d00161d18004816302c41058043826e010a105c08d0a66114c04540b1816204dc50340b18162296430b8a5504ce24b2058c0b1042206c451740b1842228bc10580b111e1082e1058a590bca0c041088a2f08a6040c19d8086841708445178967133e082c18089df06a2066c15b8291017e1a7c63f817b03e602841738a4886a304a4478430184a224b2058c0b108e20a9a0f0c30106e1015e1bc86b10af60784139827119ae149c02b80170c0e137c2f0433b899e175a0b9c46b08a6179c1a5839f05ce10ac057805f1b5e05cc29382f108b50b9e23582a7873e16320d8c46f016606c203bc5270a5a01da10ac5f91952130404a41b18aa206c2108c2db06a2010a105c20112cd07a617a815a8087010c51741a5815e001a043c99f12ce271404389de8087281c496804304ce082a079c3a301e505ee63f81e882830ec419d40438086281a077c5130195010e097814101de22c40ed8129025e0d6410888f102ce267c52b817b13be010c52480cb077a28f41eb825f1389010e52b85e3052607cc07d86610caa0a9c038892d0086271400782210331051e14982dd0d4219540a3417b8a2605ea0a3c111077a28fa077ca0701de22c40d2896700fe267a0a0ca07028208541fd82e714b211a40a380b5033e28f452a89df0036271426682f10c0a0e5e2d78171078a1472178c545015205bc0a2c1710289067e15782c30a5204d2037c19f00dd0b9e1fd8141042a29640948397195a103210acce714b10506219812f025222c4222846114b204562ae82af02820bc4173827b022a147410a85f6822b106c29483c50be604542b04461949204a452a88f113be07c40398a3d0bf62712222ca4912ce23c411989de881b10344b344338866144c52c4433940e0fec52481290866)))) (q (q (ReplayFast.packedGroup 6 0x15e0088942805b004400288488023004423a802d006e099c008802d126e186448b402d84ca0984008829a80570dfc4a3401b88b200aa008ccad00be006c008800500ce01f403b809f0182049408a821d005a026c02b8393197e30341be807480af027c2a080110552017c06088a31322275c02b895a80fb019c02f801b0022001442282b700ee03044138125022a21742088183107d01de02f801b001a0042033c01b0022017c033800d013e150415480c1130222544e98057022a252a006c00508ea003409f406780360014428405f80360e24008402b87ee06da00dc265002300ac00284750036032c0608011018a339c031836103a6027c2a0834d055a015c1ef80f4802332b422c801b08ea032c01580c106c210f403180110d8a0b2c0d4844f0726062c1a886ce8023006c23a80cb005603041b0809f0a82018c0028411069a389c32986830022269c507819b056e12140f5401188b2006c0318475019600ac06083610c420ffc0e081b713f60044214402b995a11d400d80cb00be06b470284c108ae04141598063000a01dc06281d30056283c4d3828f00cd00ae159806308ea032c1148621069a26040f6802b035101de02f801b0566018c23a80cb00ee1b140d48393087601f450789a7044e061203ec62107fe071c4c0407780ee006c002841108ea032c02f82b108ae0acc507800f042a0ab203bc4750036032c02f8e050566018c3108073069a11cc4c089d303da199405382c103521a1c03b81450a820f3202fc01b00bd018e00281b880af0af471386530d0612140a2401b82560984460824f0036001413081d300c6015c4f2406380e6244a00dccad0036027403182a310dd018e031801b014a027403e82a3117101f6002808900e601f412682e880fb221c456887f036607b422988a280c732b4673801b014a0274151828910de221c21b844f08a6051c04c81c6803732b4052809d049e0a2420d844f08a6018c46c88f7003623b2031c69700c60c44086806300fa0c1c0d5899c80c71174031809503ce062c32a86db03760fdc1ff8998814b027400280a50546209a052c09d000a0a2422780a510c6339c43380050157218400d884c814b001443380050382218204ec005079e0efc05581d308ba32b40528383013a198432a8005079e10f408880bf0226062c170839500e2080c0b6829d146902fe63f86d90cc2195400283cf045210f40dd818b02220ff41ff82e104060be414e8a3881570efc1458427000a0f3c1c180a70582199434382f702890276098842c80c7031c6b78062812b264c0e0898a80c70a6406c81490222255202fc005199d00d6147866a800b04dc23a8005006e017c00280350c42293c67382ad08ea032c03186c5069a0a4415a8129056606c417389a70e0a028405f819b02f61a7a031c005006a025402f800508ea032c0978361006a18845278129056606a421d8ce7055a0ad423580b5013a113c1d882c30282067c03180fe813b117452181110ca6195463f86db0242028411c815f143e069423c405f80be00d400280958152022e1ef802280bf00d40028a0319ce11ac23a80cb025e017c1b082ad003627ec22783b1028209dc16c82de80bf283c002c005015602541c480f108a60de411480ab000a186404e85e7025e059c21e839f069608c4234814d060210ac523830d07b6017c088808b09f2195c29382ed0d9208941e383ad07dd03c605580050c3202741c48a3702520b2415c812f02ce03c413c8a4681e31174088865318fe04840508239041e0764511400586ee02741c485e7000a0de4229834b046211a4215805f0116149c11283ef08160b8a002c09d0712114404e838904f20014055812f112a027409488e5016608a411c832d02d100160558303025e27cc04e82290712225409482c905f6070c3298c7f11ca04840508005065a09e40b440ab831e027601a83c1071202740558125145502ae0558cad133902ae09788ad015604544b140ab856e08b204eca03006b11d40aa8035026e00da01ac13702aa00d412f8db1136500d60aa80bd013a15ec09482c9006a0bd412a80f1017a113c50989ed13a60b141fe80fb0b3a05ac1d683d2806b05540788155006a027405e83350d6209d409482c9060604bc0b389f30386194c63f81f313a602ac48b409d825e05540b381290592061c30c8a47013a27a41288936830f27ec120825513a505a61ac89ec82cf22f430c889482ab32b401a40a9815226ca093c1b5136504064fd8621148500d609b80348127272c30d89cc80af01cc499403582aa04bc23a80350c32015c01b89ab117a024c52381290592027412a89e881e318641338936813b11d401b8241012b097c6d840938c3211d401b85fb066a36c4181820104aa27a400781290591015e01a862102aa04bc02b89a7117204a415b88f70126279404a824913960274521811905fa147c296896d00fe06a204ec43d08b20fdc1d7811101e2194c32b865518fe1b2436d8121078e11e405082ed062e0e343838a1f059e0d02049c0350c42015c09488f7025e22e40aa893308de024c52185fb0232272c1b4800f0b2a1c1430282af0a52152c09a40938482096c4e54057806a05540978129024a144c08a809d024e040402b809304be26f44d682331285024e04986530caa31fc35081f3017e251202bc05711d2) (q (ReplayFast.packedGroup 6 0x3504430405d806e07f4138827b0896020c0438ca8808700744318851007e00dc01188270c3a21a467380990155007601b846710a200fc01188270086219c30e8073038221a44268861004205e40ee85b50b62016c2a380e1047e007417f405b907e214415c805b006d010e0118827006e119c01f8333109a0da4120859510c218240458271108a1ac40cc85e310d100fe01f805d10d6010c006405d80ba219c01b813b10a201d401b800d0276214415c8133104e01c402e886708960aac1228ca90b0e15dc0f78861109a07c44318087107e016e208818300b5021e05a83c480eb1874434407180e200fe01f885080e300dc006806f10d2017430e886680df112c1ab405d84be003202dc0f910b9010e01b86130c2e21a43788866807f04ec01b403d827627ca018c2db07ae187430989e913ca075c1b6401f852e358a000c001003e04dc0978074803f02c412f800784ae032a000c0b1026e001c0de8000800f04dc00380b1006200f4056801f047a038c0e78297007e016c2618040807f12e42128042803f02c40038031026e035c0e7801f01d601bc01f84c300b709b4619827109e6016a01ec3a3047a03cc1a280d7012a073a018c031007a0ee41d1806f047900f60038cc1015a01040c984bf008500c60b08159007a00c419f8043009a02b2021c1650a1d00c609b80b101be11a41f683f3076e05bc0ed401f84e60c22003c00700ba010c09780b1026e01d42348031003e102c065401f811a0a1c1cf8087083e023400f8372806304dc05880cb00ba04bc09b8075076e11a42d183ea800f0174021808d025e0e7c018813701ce01c4003405d84b6030202dc0b103b5010e10b821901620cf200fcc3d0425001e058801f000e04240ed401f815e007c06e80b1014203fc02d804303b5016e09480f5016602fc16080b1025e0364046839f06960dcc1b885310a56106c20c805b0126198202dc0a102fa092c05b80fd02e20fd2021c0ff025203d40d880bf058204bc06c808d016211bc2f48043039e130c02e80930cc2092c07e83b702de016a049c6550222032c12f80f0808704bc61e803100ea055c06d400d801a0274469400d814a26cc07481071386010c4e58093139a00344e0809f01330ec422585e708c609641618141086a14640b88d40801b03a404989cd0896041c4e18463020a212404c8889014a26cc14982b9088211fc1c6811312e6081405382dd0dfe1a844a186550d8a0032089c0a50086044c65689ce8227272c30b89b28127010c4e580a50c3a26ca021c0e9020e270c05289b30226250c08a89cf0816024c0214115820e063c4e14113820a212405289b30572026444480e901f226f429286550d4205da083c0a51366041c4e7811303e626b430b82551395044e05289b3020a212404c88890cc2195429289bd01f203a2083c45f020a212405289b3013222240748467020e198432a8525137a371404c88890cc2195429289bd073a03a2083c1051092031c2174105827203a2021c6131399000600080428163000405841018002188a07fc00113f103f60008a0081eb000446f40f1800226c2074c0011389036e000891481b3000444940c1800224b205fc00112fd02f60008a2e816f000450640ad80022872054c00110b10296000813b1389027e30b89ce813b000409689c48133000409989c480c722ec30e88b880c3018c02fc06100bd025625c8c3280fb01f404540938896052a045c2d5186901f61e48e1c80ef09c46ee40758002281c038c001027202c452b800100ea04e40588071025222c452489c511e201dc07789de80ef00042f183d703320da451e899f0b2a0b54354860901b60a9a03ac00102720842038c0690272032a034c001027202c202bc057141d01961b38e0680c7297c507861314c1018630e860f1425017e53186171421015e103896c808b00040348864806f0004432402f862a0182016c205056e0cdc25a40238266006e00080e880230004022400d8a4a26f2002c55105aa0622000c011000200b400282c9016e00ba002c00504be00040088056800b0004016801105660f7c0174001805a004400284750236000405e8037001a0bc46d8400d8022000401689b308ea00dc05e80fd00ed00060068001000a046c016847505e20034000802d08ea097419e400d805a0044093800102360032000c02d002211d403180cb01520aac000839307be06a40fa80230d8a114c1a68215055a0dbc032400188ea00b40658011015217ec002801b035210ec00082b90202017c1b0824900e20ab41a6811f03a5017e0168063002201ec0c2808a800300b400d81a9087611d40658011015217ec002806300ea01c403e800108ee071c02f407188ea00b40658011015206b42bb8e05020a06a41558063034e07b41668191004a07d40d1841504461aa200dc02d00c6004423a80cb0d8a0d3400d8361022e01c4083808b87be07d200dc02d069a11d40658011015217ec08080630036022a03ec02d069901de0028da680eb001401686a280cf11a41f9854f015900b612b802d002204ac469405791a6027c2a8802e805b00b40088066805b00442188cad005a01d4008800503ea015c36281d3137a0e4c21d81c707ee0ffc0f14057805a00440fa83830cc21954218807500ae389c151888880eb0044049806784c6244202fccad03e9) (ReplayFast.packedGroup 6 0x1a40ce8003000a00ec0fb82710396143c01e8cbb002100f612f867c807700fc1d28db4807300f40388c12800b0044048800300720014491807d197600ec022806d0046027e02d8bdc80770294049803a80fb0214034801103fe143c37983a500fa36d404f80a901262f9c6658be2813f07fc03483a51b6a0214287807d0de6027c064809d1821027e5f88ccb17e901b606480b31821011660a80c917d900ee5ef80c9182500e60ff839d007201a404284c3033a005413882af052e30cc1ec403983fe042c66081cf00d1004e5d7809317650016008809100d2021400282af0d62091405e4005812201a4042819d03fe027a001c011012204cc02e80bb03fe000c01d809b002615f403680050072072405e80450d620d52022c0bb00ba000c0088091026600ec491857d03fe026c009806d000a02f401c81c9016a363c2b18045001a244c11a8876817b245c49b8617126502d60088091026602ec01d809b00ba000c2be81ff002601b404fc00506a900e602e8091000602ec0088133007615f40ff809b002601b40028d1b00720734157835480d7119423f844b06a900ee07c8010800707fc04880110266027c042803b00d2067405d839d002607ec1388003016a0d8c23280c308fa01ac05e8d8f0a5e02fc0fc838b030213a41e883eb1246031405581e0817f0dec2ac80e4817b02441aa406b83fe02440348085033a004409980bb002607ec138836319520d5201dc091002204cc03481ff010a02ec07c83850a9e06742328013007607ec0268271046e007c28582e50d1500ee01d806a813f00440488133013e033c05d81ff00d2021405e80a9185502f605a80a9013a30a204fc011012204cc05d81ff177601a4042809f177202d40498bb6816b06741b38015002609c40fd409182760042035c4650b1a01ac683408f887e283a042cda1122d01a60d0891680932fd40498be6805f042c0034027805e02d40548093179a12f436a8bad004e07140488365009205cc1048507011e2f6414b83dd00d20eac1948a2d115e01ec43140498152024c5e680b506ca01240e24027815202d40498bcd097a00bc013814317a612c404285dd0bbe2f645eb83dd09b615541338db517aa14543008486810b02a40498bcd0daa2eb425e839917aa135c64d850717b2138c1ee8bc702a6014c042404984ce358c00f8335004900be017818d017a02a402440bd816a02b42e18027041202a45e38bd300a613740498bcd0daa2eb40428152816b027c0548bce805f02a401786fd09c201262e68bd8805f00bc25e850d01522f5c2e48bd8805f00bc01e85d318ad00be2e98bd6804f2f0462080a9009230c4013802f0c6a33d405a8c40816f0e8400340b59aba30da01ec32f007902ce198803c80b3016401e40b1872200f2057c407007902b6200803c81570fe401e40a9864e00f2052c3250079027e18f803c813b0c7401e4093863200f2038c3390079012e0258070808b1bc40224019818a006414a40018436000410f408d87421c1c1ae408188fe001a03ac465000d01ce1e5826e809b01341a3803c808b02c4022403f868a00fc01e4041808200f202dc2ef007b016c4f6813b026e00f202dc00701f2001c0398083003a02344ea802300ea016c50f861d144101d603a80070102008451140818106024c16d80811312058c4a9408d85260ad4046820505ba1a8432a852500450236049898880b7022c043889d0126001c046833313aa020c16d80811312216c01185250caa1a8401a89bb0de2016a049ccad011b01d4511408b81f2001a043c133000d01d603a8617143d020e09c800680f3106c373407584ce2472039c1331139016e096813301f2227409c802311ce0074292865318fe12d40c78294807b0044054401b833a0012003c01b0162016c01e8007001900f6058803d04c2032a01ec229007a04dc134405b84ce030201ec011003a02c409b803c807f00fc191805a80e313646cf402b997e00ac03c889080df081430b89aa80bb04b4094801a80b7016c1908bec80b70c7c01fc20b064e16da01ec0ef03b500de47b80318c3a23e2000c1390001008e05e805b027200f4515803f017a008c00689f31466185c51b803113ae00dc513861d03e228d447482d7027900c605e8023001a0b4409e8030807b00744f9803f146601c451980bd0046003409988a313e6092401b8a270882187451a844b055603b4037812d048a32a41c6857711d2264405382050dfe021c4ad40238452008c01e80bc8047003405e8139004600fc5194023804628ac05e812d11d200741478617005a28dc6568990804702f4011805d007e28cc05e82db0266228c14782b905ba1a8432a8111144e00dc15f80718c2e28da02ec03f146602f400e8207040a256c4c8805d146e0b54179803080bb185c519405b827602f2021c139003900fe1338920806f27cc4eb8a33006e003430e8a35017a04b4474861700e628dc04c8a2a806f27cc51985fb0063187451a4023825a23a200ec01d105a04b401b401d806e04ec428801d10d6008c30b8866804700c44348023104e007443585e510a20ae401f803704aa21341cd88630dd2218411a8563008636a441f4043844204742208197019a00d2018c01d10d6184c428401d90a200fc01b8467003a218c0218867066638842d48133104e016c02e88690062))) (q (ReplayFast.packedGroup 6 0x5341a480b507c60f9420b4017800602b405780b5001f05344fd4005802e0014157807d0042003c03a806b0031005e0028cad006a00ec00b80bd00ed00d600280338236002200bc0030c3a26a2007c6610caa036c011400980da32b405b80730119001600182db00be000c14982b9055e001401186170056025c036844300f6036c28f85290a5e15d401d86530cb2195409a8c7f0d7e1a841af82dd082601bc49b824701ca0284022400580060134011861700560204023807b01b6291c28f838d0cb2016c0ae4003800a02d40008029141e0004004800300ba00da001c017009e00a400180b7000202fc02e80cb01620102004c017009e008c15c845f00120a4c00780db0ca6195463f86a1048e030c16e400f802e013c043838d0052003c00180b7017e008c01980ab013d00260438008802f033c00b4033800600045214017800a000406f8029010e018c030808b195a008c02e80c9002e194c63f80d3134d005e03d80030002290c29180d51429003e0008061008632b40414005800a01c40458005008e013405b841d0002025401480b700f2167c023841d009a01842d7851d002d001600080990009002e01c80b31829002600088b8800b00fc043805d0052022c01d80030002010405f8065060a018401180c900c6002c0048cad00f6020c05c80a5001e0012001c14d011600a40008053000632b403085fb006607fc02b82af0056025c297857501ca0b4c0658a61001a0e6c499825313c900ce0008033010e22e2019c001000632b4507802300ba02ec1498da501b5000e029806d00760004041808700ba000c01180630192283c007c08f014e269a001c00100da00ec02e809d010e014404080830bf6046428f8033001e234447588d510e201fc06d88c90caa008435080350005003e000803302fe0274043808308be02a44c989bf014e003c07189d9004203a2054c001006602740438083015203a403d80211116003c44740a988be0004019817f013a021c041802701c600840538003001e25d2019c0870106238c01180e70065027604380830196283c45c89a700ef029c04780228087018c011807b0086297a024c0c5009202a46324013802602740548c1080eb034c0f9897a80e70364185406b809a01ac0238076803701d40394005800a006a047c2c70035010e021801a80d301a400d4083811e006a02cc05900350066041801880df01bc00d402d805a006a02bc057003503ae1dd801a81d3020c0a7405580aa006a073c4550035028e051801a81c70a0400d40e18892006a06fc083052903761a9801a818f031c00d40db8a4a006a06cc0830c6d035e041857c81ab0a7c00d40d3896a006a053c0a7003501ee03d801a8137020c04d40d181aa006a066c0d10035030e061801a8173020c05c40c18106087205ec205003500ce00d89830066029c160810e8067020c00d803301a6260a049c0751a8200f40204091858a08aa015c04d03c90076041802b003901de049818f016201dc0204071816e0d12013c083005232b410e8411010e026c5d68c0f016e02a2001c083071a223c4be803311b60a0c42740018052000c1338001000e0d52001c0290002024401180830a26099c001801c8003000401f8029009e020c1338255003a008c001c0030181007e04180cd003900062ef82670116007c03880290bba02f41aa808300ea09fc30486050c1a09c413e816f0002074425e84bf069e009a067c04d010103364b8820714250016053800480c7018c44b40cb91ee238430b88fa819300dc47040c5813a0122060c01d0052097c12a8087122e00344898877051e173a05fc04d050902c601e80b1061d02965fe80a517fd02f612f825b0a1d02ee15c82ba816b00a4029c083018900960ad8a12803f12e400f850b00a60092058c4df0021020603a8080807700ec00d4017868a005c1c04099807a0fc2003c36b000d025e6c78006811b023400340198032001a03cc079000d024e04c800681230e1c003408583de001a03ec245000d01de0ef800680e33704003406d85d6001a035c0ed000d014e6d48006804300840034051888e001a027c39d000d0136225800680830d0c020404786ba001a008c50f0022141a022c20d02e9010e2c28150807b143c0088c9a807702c401140298276001a00dc08300390046003801b097a12e425d8501002237045f28be10be2297c2e98bdc8023140c25c84bd003602a463085030152140425d84b9097a12fc01d8011003600f426e8dc1032a12946218c630da600a40d7805114be011c4b786690cda171411d83a5190a1c3c63280e3037e0c4c21085ff020100f60c68bc90152313a00dc503013a06342818093007a006c5e5403d897e19a45e2803b0972013c5f7401b8a0600ec008809309ba014c6428d4703aa2eec1be8bf08023004425e8503003631740548bda807712fc0ca84bd0a06009e0138bd1013a3152019c08f0039006e04e809317d1005603188948023140c25c84bd000e0e3435b80230162010a002ccad1305000e04281ff0006006c0344003800601ac008400380220e84002800303fe025c00a8375007d00560ff8003000a0244034803b010a06740fb827105aa01dc0e58033009a005401e853300c100ce048808500d206740ff8003000a00ec0fb80770022358c0228033052d0116048808503fe) (q (ReplayFast.packedGroup 4 0x1ac65680b5110e029c016826b051a048c003400980020052003c085011100160028007011600a401d800900160ae4656802300aa060c04780a7127d002e01d810d013600740058cad0182009c606400b995a0152004c00900160154034801f13e6252c0e1865318fe0004339817d014209444e980fb00ce014a005c003021a007401d8a1301ba0b1401187d71296070c329865918fe1c24348864d0ce6034402c891704a2274c07b85990146024433c804b04b6090c110800c80130ae4004800b0046060c4b8400b8c2e000a004c0030c2e007a003c005000e0434004808b013500260008029001200bc01980608013022c29d40058052002c0458011000a046c00780231422260407580091425003e04580110025002e001808b00220014014800b015a02bc00780de80170004045802900760044002810d0236008c221807b14220354329865918fe193435f80131302029c06380d3019a104c06f835b01320bb4059800b01ae30b2009c001195a0182008c029000e0abc008802b0002000c28f80970162040c03580230032110c03d80ad00821b7400d4011800e00140818023088601ec00b80010056147c15780970046004c36e80410a1e00f4008825104b601247148093004a280a009c0970026006e6038ab3156a00ec2f382a50036) (ReplayFast.packedGroup 2 0x174002802911c20014000808710dd0006000804f000d0006002802300f6036c32a86a1001223640028003000200c40038021004d0026002829300020ad416e8cad01c1000600280290002032a003c029000a000406780c8800b000c04380050052002444a8617117a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22349 : (runProg 6 (evenMask 217) (s22349,get4 s22349 0) p22349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s22349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1203,Z5738,Z1203,Z1203⟩,⟨Z2250,(R Z6903 u74 74),Z2250,Z2250⟩,(R u64 Z3216 64)⟩,⟨⟨Z270,Z5099,Z270,Z270⟩,⟨(R u93 Z1492 93),(R Z5998 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2490 49),Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5316 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,(R Z6256 u75 75),Z1756,Z1756⟩,Z2669,Z3861⟩,⟨⟨Z986,(R (R Z5538 u56 56) u120 120),Z986,Z986⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z6634 u108 108),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,Z2988,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z7110,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3283 64)⟩,⟨⟨Z300,Z5159,Z300,Z300⟩,⟨(R u93 Z1528 93),(R Z6035 u74 74),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2519 113),Z3615⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u35 Z1824 35),Z6412,(R u35 Z1824 35),(R u35 Z1824 35)⟩,Z2754,Z4010⟩,⟨⟨(R u93 Z1077 93),Z5578,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2061 103),Z6684,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3026,Z4374⟩⟩,⟨⟨⟨Z88,Z4810,Z88,Z88⟩,⟨(R Z1381 u28 28),Z5846,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2336 45),(R Z7505 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3373⟩,⟨⟨Z357,(R (R (R Z5204 u20 20) u56 56) u120 120),Z357,Z357⟩,⟨(R u29 Z1567 29),Z6094,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2553 113),Z3675⟩,⟨⟨Z830,Z5434,Z830,Z830⟩,⟨(R (R Z1867 u68 68) u99 99),Z6462,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,Z2787,Z4138⟩,⟨⟨Z1134,(R (R Z5634 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2151,(R Z6794 u68 68),Z2151,Z2151⟩,Z3050,Z4470⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4885 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5870 u56 56) u120 120),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2398 45),(R Z7749 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩,⟨⟨(R u80 Z393 80),(R (R Z5264 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z6184 u74 74),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R u113 Z2603 113),Z3793⟩,⟨⟨Z928,(R (R Z5490 u56 56) u120 120),Z928,Z928⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,Z2942,Z4218⟩,⟨⟨Z1160,Z5700,Z1160,Z1160⟩,⟨Z2199,(R Z6843 u68 68),Z2199,Z2199⟩,(R (R Z3099 u108 108) u128 128),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4694 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5744,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2259,Z6947,Z2259,Z2259⟩,(R Z3260 u128 128)⟩,⟨⟨Z287,(R (R Z5123 u56 56) u120 120),Z287,Z287⟩,⟨(R u93 Z1497 93),(R Z6006 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2506 113),Z3545⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,Z6350,Z1762,Z1762⟩,(R Z2676 u120 120),Z3880⟩,⟨⟨Z1019,(R (R Z5547 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6648 u108 108),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z2993,Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z5799,Z1307,Z1307⟩,⟨(R u109 Z2321 109),(R Z7130 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3320⟩,⟨⟨(R Z322 u39 39),Z5173,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1532 93),Z6050,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2524 49),Z3633⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5403 u20 20),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u35 Z1828 35),(R Z6424 u108 108),(R u35 Z1828 35),(R u35 Z1828 35)⟩,Z2769,Z4030⟩,⟨⟨Z1096,(R (R Z5582 u56 56) u120 120),Z1096,Z1096⟩,⟨Z2069,Z6704,Z2069,Z2069⟩,Z3031,Z4402⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z4834 u56 56) u120 120),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5853 u56 56) u120 120),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2357 109),Z7543,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3392⟩,⟨⟨Z365,Z5219,Z365,Z365⟩,⟨(R u93 Z1581 93),Z6122,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3710⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,(R u103 Z2829 103),Z4156⟩,⟨⟨Z1141,Z5645,Z1141,Z1141⟩,⟨Z2159,(R Z6808 u68 68),Z2159,Z2159⟩,Z3055,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4899 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1461 92),(R Z5954 u68 68),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7797 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3488⟩,⟨⟨(R u1 Z408 1),(R (R Z5281 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6196 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2616 113),Z3810⟩,⟨⟨Z934,Z5500,Z934,Z934⟩,⟨Z1966,(R Z6602 u108 108),Z1966,Z1966⟩,Z2962,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1169,(R (R Z5704 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2212,(R (R Z6856 u68 68) u108 108),Z2212,Z2212⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4576 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1230,(R (R Z5748 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u45 Z2300 45),(R Z6994 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z292,Z5139,Z292,Z292⟩,⟨(R u29 Z1502 29),(R Z6014 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3572⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6378,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R Z2680 u120 120),Z3978⟩,⟨⟨Z1028,(R (R Z5555 u56 56) u120 120),Z1028,Z1028⟩,⟨Z2043,Z6662,Z2043,Z2043⟩,Z2997,Z4342⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4785 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1328 u28 28),Z5810,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2325 109),(R Z7203 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨(R u103 Z335 103),(R (R Z5183 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1536 93),Z6070,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2529 49),Z3641⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5411 u20 20),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,Z2779,Z4038⟩,⟨⟨Z1111,Z5603,Z1111,Z1111⟩,⟨(R u109 Z2110 109),(R Z6723 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3038,Z4414⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R (R Z4855 u56 56) u120 120),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5858 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2362 109),Z7625,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨(R Z375 u16 16),Z5232,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1592 93),Z6148,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 (R u35 Z2578 35) 49),Z3726⟩,⟨⟨(R Z904 u20 20),Z5468,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1924,Z6482,Z1924,Z1924⟩,(R u103 Z2833 103),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z1145,Z5658,Z1145,Z1145⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6822 u68 68) u108 108),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u64 Z3063 64),Z4526⟩⟩,⟨⟨⟨Z247,Z5070,Z247,Z247⟩,⟨(R u93 Z1484 93),(R (R Z5966 u68 68) u75 75),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7835,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3496⟩,⟨⟨Z478,(R (R Z5303 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1734 u33 33),(R Z6212 u74 74),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R Z2650 u20 20) u56 56),Z3821⟩,⟨⟨Z967,(R (R Z5505 u56 56) u120 120),Z967,Z967⟩,⟨Z1972,Z6610,Z1972,Z1972⟩,Z2975,(R Z4258 u20 20)⟩,⟨⟨Z1184,Z5718,Z1184,Z1184⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R Z6865 u68 68) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,(R u64 Z3169 64),(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4716 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1241,(R (R Z5770 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u109 Z2313 109),(R Z7041 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z296,Z5148,Z296,Z296⟩,⟨(R u29 Z1506 29),(R Z6022 u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2514 113),Z3594⟩,⟨⟨(R Z722 u74 74),(R Z5373 u20 20),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u35 Z1820 35),Z6394,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u113 Z2713 113),Z3998⟩,⟨⟨Z1042,Z5569,Z1042,Z1042⟩,⟨(R (R Z2053 u39 39) u56 56),Z6676,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3006,Z4358⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1358 u74 74),Z5814,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2330 45),(R Z7312 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩,⟨⟨Z347,(R (R Z5187 u56 56) u120 120),Z347,Z347⟩,⟨(R u29 Z1556 29),Z6082,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2549 113),Z3647⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5422,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,(R Z2783 u120 120),(R Z4126 u20 20)⟩,⟨⟨Z1124,Z5608,Z1124,Z1124⟩,⟨(R u109 Z2122 109),(R Z6740 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3046,Z4450⟩⟩,⟨⟨⟨Z154,Z4863,Z154,Z154⟩,⟨(R u92 Z1452 92),(R (R Z5865 u56 56) u120 120),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2383 45),Z7680,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨Z382,(R (R Z5254 u56 56) u120 120),Z382,Z382⟩,⟨Z1604,Z6156,Z1604,Z1604⟩,(R u49 Z2588 49),Z3758⟩,⟨⟨Z921,Z5476,Z921,Z921⟩,⟨Z1943,(R Z6544 u108 108),Z1943,Z1943⟩,(R u113 Z2927 113),Z4198⟩,⟨⟨Z1149,Z5677,Z1149,Z1149⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6827 u68 68),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3080,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨Z261,Z5091,Z261,Z261⟩,⟨(R u93 Z1488 93),(R Z5982 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2457 u16 16),Z3505⟩,⟨⟨Z525,(R (R Z5308 u56 56) u120 120),Z525,Z525⟩,⟨Z1749,(R Z6224 u74 74),Z1749,Z1749⟩,(R (R Z2654 u20 20) u56 56),Z3830⟩,⟨⟨Z972,Z5527,Z972,Z972⟩,⟨Z1976,Z6620,Z1976,Z1976⟩,Z2983,(R Z4286 u20 20)⟩,⟨⟨Z1197,Z5733,Z1197,Z1197⟩,⟨Z2244,Z6889,Z2244,Z2244⟩,(R Z3207 u128 128),(R (R Z4658 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4678 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1204,(R (R Z5739 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2253,(R Z6905 u74 74),Z2253,Z2253⟩,Z3237⟩,⟨⟨Z276,Z5109,Z276,Z276⟩,⟨(R u93 Z1493 93),(R Z6000 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2491 49),Z3536⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5317 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R Z6270 u75 75),Z1759,Z1759⟩,Z2670,Z3866⟩,⟨⟨Z988,Z5539,Z988,Z988⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z6636 u108 108),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z2989,Z4314⟩⟩,⟨⟨⟨Z35,Z4730,Z35,Z35⟩,⟨(R u93 Z1281 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z7111 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z302,(R (R Z5161 u56 56) u120 120),Z302,Z302⟩,⟨(R u93 Z1529 93),(R Z6036 u74 74),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2521 113),Z3617⟩,⟨⟨Z750,(R (R (R Z5399 u20 20) u56 56) u120 120),Z750,Z750⟩,⟨(R u35 Z1825 35),Z6418,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R Z2756 u56 56),Z4012⟩,⟨⟨(R u93 Z1083 93),Z5579,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2063 103),Z6692,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3028,Z4386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1382 u28 28),(R (R Z5847 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2338 45),(R Z7524 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3375⟩,⟨⟨Z359,Z5212,Z359,Z359⟩,⟨(R u29 Z1568 29),Z6114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2554 113),Z3689⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R Z6466 u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,(R (R Z2810 u39 39) u56 56),Z4142⟩,⟨⟨Z1135,(R (R Z5639 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2152,(R Z6798 u68 68),Z2152,Z2152⟩,Z3052,Z4478⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4890 u56 56) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u92 Z1457 92),(R (R Z5871 u56 56) u120 120),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2409 109),(R Z7751 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3463⟩,⟨⟨(R u80 Z394 80),Z5265,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u80 Z1646 80),(R Z6186 u74 74),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨Z931,(R (R Z5495 u56 56) u120 120),Z931,Z931⟩,⟨Z1956,Z6554,Z1956,Z1956⟩,Z2946,Z4226⟩,⟨⟨Z1161,Z5701,Z1161,Z1161⟩,⟨(R u35 Z2204 35),(R Z6844 u68 68),(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R u45 (R u29 Z3115 29) 45),Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4696 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5745,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z2266 u12 12),Z6959,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3261 u128 128)⟩,⟨⟨Z288,Z5124,Z288,Z288⟩,⟨(R u93 Z1499 93),(R Z6008 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2507 113),Z3547⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5329 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,Z6354,Z1763,Z1763⟩,(R Z2677 u120 120),Z3881⟩,⟨⟨Z1022,Z5552,Z1022,Z1022⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6654,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z2994,Z4330⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1315,(R (R Z5803 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2322 109),(R Z7145 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨(R Z323 u39 39),Z5175,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1533 93),Z6052,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2525 49),Z3635⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1830,Z6426,Z1830,Z1830⟩,Z2770,Z4032⟩,⟨⟨Z1101,(R (R Z5583 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z2082 u120 120),(R Z6713 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3032,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4839,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1443 92),Z5854,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2358 109),Z7544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3393⟩,⟨⟨Z366,Z5225,Z366,Z366⟩,⟨(R u93 Z1582 93),Z6130,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2558 113),Z3715⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6474,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2830 103),Z4162⟩,⟨⟨Z1142,(R (R Z5647 u56 56) u120 120),Z1142,Z1142⟩,⟨Z2170,(R (R Z6811 u68 68) u108 108),Z2170,Z2170⟩,(R u64 Z3057 64),Z4502⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4900 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1469 29),(R Z5958 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),(R Z7800 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3489⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5282,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6204 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2626 u99 99),Z3813⟩,⟨⟨Z936,Z5502,Z936,Z936⟩,⟨Z1967,(R Z6604 u108 108),Z1967,Z1967⟩,Z2965,Z4246⟩,⟨⟨Z1172,Z5710,Z1172,Z1172⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6857 u68 68),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u109 (R u93 Z3150 93) 109),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4710 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1233,(R (R Z5749 u56 56) u120 120),Z1233,Z1233⟩,⟨(R u45 Z2303 45),Z6995,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3268 64)⟩,⟨⟨Z293,Z5143,Z293,Z293⟩,⟨(R u29 Z1503 29),(R Z6016 u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2511 113),Z3575⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z6382,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,Z2681,Z3982⟩,⟨⟨(R u92 Z1030 92),Z5556,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2045,Z6664,Z2045,Z2045⟩,Z2998,Z4350⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4788 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1330 u28 28),(R (R Z5811 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2326 109),(R Z7207 u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩,⟨⟨(R u103 Z336 103),Z5184,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1553,(R Z6074 u108 108),Z1553,Z1553⟩,(R u49 Z2530 49),Z3642⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,Z2780,Z4042⟩,⟨⟨Z1114,(R (R Z5604 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u109 Z2115 109),(R (R Z6724 u68 68) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3042,Z4418⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4859,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u92 Z1448 92),(R (R Z5859 u56 56) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2363 109),Z7630,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3451⟩,⟨⟨(R Z377 u16 16),(R (R Z5243 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1593 93),Z6150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49),Z3729⟩,⟨⟨(R Z906 u20 20),(R (R Z5469 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1936,Z6486,Z1936,Z1936⟩,(R Z2835 u120 120),Z4186⟩,⟨⟨Z1146,(R (R Z5659 u56 56) u120 120),Z1146,Z1146⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6824 u68 68),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u64 Z3064 64),Z4530⟩⟩,⟨⟨⟨Z249,(R Z5079 u20 20),Z249,Z249⟩,⟨(R u93 Z1485 93),(R Z5974 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z7844,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3498⟩,⟨⟨(R Z480 u12 12),Z5305,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1735 u33 33),(R Z6214 u74 74),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2651 u20 20) u56 56),Z3823⟩,⟨⟨Z968,(R (R Z5517 u56 56) u120 120),Z968,Z968⟩,⟨Z1973,Z6612,Z1973,Z1973⟩,Z2976,(R Z4260 u20 20)⟩,⟨⟨Z1193,(R (R Z5721 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R Z6866 u68 68) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,Z3201,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4718 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1249 u120 120),Z5774,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 Z2314 109),(R Z7056 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3276 64)⟩,⟨⟨Z297,Z5152,Z297,Z297⟩,⟨(R u29 Z1507 29),(R Z6024 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2516 113),Z3595⟩,⟨⟨Z724,(R Z5375 u20 20),Z724,Z724⟩,⟨(R u35 Z1821 35),Z6402,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u113 Z2719 113),Z4002⟩,⟨⟨(R u29 Z1044 29),Z5572,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2057 103),Z6678,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3009,Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z5840,Z1360,Z1360⟩,⟨(R u45 Z2331 45),(R (R Z7381 u75 75) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩,⟨⟨Z353,(R (R Z5188 u56 56) u120 120),Z353,Z353⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2550 113),Z3649⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5425,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1856,Z6442,Z1856,Z1856⟩,(R Z2784 u120 120),Z4130⟩,⟨⟨Z1125,(R (R Z5613 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2133,(R (R Z6741 u68 68) u108 108),Z2133,Z2133⟩,Z3047,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4864 u56 56) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5866,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2385 45),Z7685,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨Z383,Z5255,Z383,Z383⟩,⟨Z1606,Z6160,Z1606,Z1606⟩,(R u49 (R u35 Z2589 35) 49),Z3759⟩,⟨⟨Z923,(R (R Z5477 u56 56) u120 120),Z923,Z923⟩,⟨Z1946,Z6546,Z1946,Z1946⟩,(R u113 Z2933 113),Z4202⟩,⟨⟨Z1154,(R (R Z5689 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2189,(R Z6840 u68 68),Z2189,Z2189⟩,(R u92 Z3082 92),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨Z262,Z5093,Z262,Z262⟩,⟨(R u93 Z1489 93),(R Z5984 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u80 Z2470 80),Z3506⟩,⟨⟨Z531,(R (R Z5309 u56 56) u120 120),Z531,Z531⟩,⟨Z1751,(R Z6238 u75 75),Z1751,Z1751⟩,Z2662,Z3847⟩,⟨⟨Z981,(R (R Z5528 u56 56) u120 120),Z981,Z981⟩,⟨(R u103 Z2006 103),Z6624,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2984,(R Z4288 u20 20)⟩,⟨⟨Z1198,(R (R Z5734 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,(R Z3208 u128 128),(R (R Z4660 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4680 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1209,Z5740,Z1209,Z1209⟩,⟨Z2254,(R Z6920 u75 75),Z2254,Z2254⟩,(R Z3258 u128 128)⟩,⟨⟨Z277,Z5110,Z277,Z277⟩,⟨(R u93 Z1494 93),(R (R Z6002 u68 68) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2498 49),Z3538⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5318 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1760,(R Z6274 u75 75),Z1760,Z1760⟩,Z2674,Z3868⟩,⟨⟨Z1016,Z5541,Z1016,Z1016⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z6640 u108 108),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,Z2990,Z4316⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),Z5797,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z7112,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩,⟨⟨Z305,Z5162,Z305,Z305⟩,⟨(R u93 Z1530 93),(R Z6038 u75 75),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2522,Z3620⟩,⟨⟨(R Z776 u75 75),(R Z5400 u20 20),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u35 Z1826 35),Z6420,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R Z2757 u56 56),Z4022⟩,⟨⟨Z1091,Z5580,Z1091,Z1091⟩,⟨(R u103 Z2065 103),Z6694,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3029,Z4388⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4822 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1383 u28 28),(R (R Z5848 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2339 45),(R Z7539 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3382⟩,⟨⟨Z360,Z5217,Z360,Z360⟩,⟨(R u29 Z1569 29),Z6118,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2555 113),Z3690⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),(R Z6468 u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,(R u103 Z2827 103),Z4146⟩,⟨⟨Z1137,(R (R Z5643 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2156,(R (R Z6799 u68 68) u108 108),Z2156,Z2156⟩,(R u64 Z3053 64),Z4486⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4894 u56 56) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5935,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7752 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3464⟩,⟨⟨(R u80 Z399 80),Z5267,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u92 (R u80 Z1649 80) 92),(R Z6188 u74 74),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,(R u113 Z2612 113),Z3799⟩,⟨⟨Z932,Z5496,Z932,Z932⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,Z2958,Z4234⟩,⟨⟨Z1165,(R (R Z5702 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u35 Z2207 35),(R Z6845 u68 68),(R u35 Z2207 35),(R u35 Z2207 35)⟩,(R u45 (R u29 Z3121 29) 45),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4698,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1228,Z5746,Z1228,Z1228⟩,⟨(R u45 Z2297 45),Z6974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3263⟩,⟨⟨Z289,(R (R Z5134 u56 56) u120 120),Z289,Z289⟩,⟨Z1500,(R Z6010 u68 68),Z1500,Z1500⟩,(R u113 Z2508 113),Z3550⟩,⟨⟨Z671,(R (R (R Z5336 u20 20) u56 56) u120 120),Z671,Z671⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z6362,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,Z2678,Z3885⟩,⟨⟨(R u92 Z1024 92),Z5553,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2030,Z6658,Z2030,Z2030⟩,Z2995,Z4334⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4780 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,Z5804,Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R Z7152 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R u103 Z330 103),(R (R Z5179 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1534 93),Z6054,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2526 49),Z3637⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1832,Z6428,Z1832,Z1832⟩,Z2777,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z1107,(R (R Z5594 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2083,(R Z6719 u68 68),Z2083,Z2083⟩,Z3033,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4845 u56 56) u120 120),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u92 Z1444 92),Z5855,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2360 109),Z7559,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩,⟨⟨Z369,Z5230,Z369,Z369⟩,⟨(R u93 Z1583 93),(R Z6144 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5464,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6476,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2831,Z4170⟩,⟨⟨Z1143,(R (R Z5648 u56 56) u120 120),Z1143,Z1143⟩,⟨Z2179,(R Z6819 u68 68),Z2179,Z2179⟩,(R u64 Z3058 64),Z4506⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1477 29),(R (R Z5962 u68 68) u74 74),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z7810,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3491⟩,⟨⟨Z465,(R (R Z5294 u56 56) u120 120),Z465,Z465⟩,⟨Z1712,(R (R Z6208 u74 74) u108 108),Z1712,Z1712⟩,Z2628,Z3816⟩,⟨⟨(R Z959 u20 20),(R (R Z5503 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1969,Z6606,Z1969,Z1969⟩,Z2967,Z4250⟩,⟨⟨Z1180,(R (R Z5713 u56 56) u120 120),Z1180,Z1180⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R Z6863 u68 68) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,(R u109 (R u93 Z3151 93) 109),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4712 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,Z5750,Z1238,Z1238⟩,⟨(R u45 Z2304 45),(R Z7016 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z294,(R (R Z5144 u56 56) u120 120),Z294,Z294⟩,⟨(R u29 Z1504 29),(R Z6018 u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3589⟩,⟨⟨Z696,(R Z5368 u20 20),Z696,Z696⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,(R u49 Z2682 49),Z3990⟩,⟨⟨(R u92 Z1033 92),Z5567,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2048,Z6666,Z2048,Z2048⟩,Z2999,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4789 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1337 92),(R (R Z5812 u56 56) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2328 109),(R Z7285 u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨(R u103 Z345 103),Z5185,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1554 29),(R Z6075 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49),Z3644⟩,⟨⟨(R u80 Z818 80),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,(R Z2781 u120 120),Z4046⟩,⟨⟨Z1116,Z5605,Z1116,Z1116⟩,⟨(R u109 Z2116 109),(R Z6736 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3043,Z4426⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z5863 u56 56) u120 120),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2364 109),(R Z7645 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3452⟩,⟨⟨(R Z379 u16 16),Z5244,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1594 93),Z6152,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2586 49),Z3738⟩,⟨⟨(R Z907 u20 20),Z5474,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,(R u49 Z2895 49),(R Z4190 u20 20)⟩,⟨⟨Z1147,(R (R Z5668 u56 56) u120 120),Z1147,Z1147⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6825 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3066,Z4534⟩⟩,⟨⟨⟨Z250,(R Z5081 u20 20),Z250,Z250⟩,⟨(R u93 Z1486 93),(R Z5978 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z7846,Z2435,Z2435⟩,Z3500⟩,⟨⟨(R Z481 u12 12),Z5306,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1736 u33 33),(R Z6216 u74 74),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2652 u20 20),Z3824⟩,⟨⟨Z969,Z5518,Z969,Z969⟩,⟨Z1974,Z6614,Z1974,Z1974⟩,Z2978,(R Z4276 u20 20)⟩,⟨⟨Z1195,Z5722,Z1195,Z1195⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6867 u68 68) u108 108),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,(R Z3205 u128 128),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4720 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1251 u120 120),(R (R Z5779 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2315 109),Z7083,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z298,(R (R Z5153 u56 56) u120 120),Z298,Z298⟩,⟨(R u29 Z1508 29),Z6030,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5378 u20 20) u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u35 Z1822 35),Z6404,(R u35 Z1822 35),(R u35 Z1822 35)⟩,Z2731,Z4006⟩,⟨⟨(R u93 Z1070 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2058 103),Z6680,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3018,Z4366⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4804,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1374,(R (R Z5843 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2333 45),(R Z7390 u75 75),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3359⟩,⟨⟨Z354,(R (R Z5189 u56 56) u120 120),Z354,Z354⟩,⟨(R u29 Z1564 29),Z6086,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3651⟩,⟨⟨(R u80 Z823 80),Z5426,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6444,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2785,Z4134⟩,⟨⟨Z1131,(R (R Z5621 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2136,(R (R (R Z6757 u68 68) u74 74) u108 108),Z2136,Z2136⟩,Z3048,Z4462⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4872 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u92 Z1454 92),Z5868,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2386 45),(R Z7741 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩,⟨⟨(R u80 Z387 80),Z5258,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6178 u74 74),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 (R u35 Z2591 35) 49),Z3763⟩,⟨⟨Z926,Z5478,Z926,Z926⟩,⟨Z1947,Z6548,Z1947,Z1947⟩,(R u113 Z2934 113),Z4206⟩,⟨⟨Z1155,(R (R Z5694 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u35 Z2197 35),(R (R Z6841 u68 68) u108 108),(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R u92 Z3087 92),Z4542⟩⟩,⟨⟨⟨Z263,Z5096,Z263,Z263⟩,⟨(R u93 Z1490 93),(R Z5990 u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u80 Z2476 80),Z3527⟩,⟨⟨(R Z536 u12 12),Z5311,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1753,(R Z6242 u75 75),Z1753,Z1753⟩,Z2664,Z3852⟩,⟨⟨Z984,Z5529,Z984,Z984⟩,⟨(R u103 Z2013 103),(R Z6630 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2985,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z1199,Z5735,Z1199,Z1199⟩,⟨Z2247,(R Z6894 u108 108),Z2247,Z2247⟩,Z3209,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4692,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1215,(R (R Z5743 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2256,(R (R Z6925 u75 75) u108 108),Z2256,Z2256⟩,(R Z3259 u128 128)⟩,⟨⟨Z286,(R (R Z5111 u56 56) u120 120),Z286,Z286⟩,⟨(R u93 Z1496 93),(R (R Z6004 u68 68) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 (R Z2505 u33 33) 49),Z3540⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5321 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R Z6278 u75 75),Z1761,Z1761⟩,(R Z2675 u120 120),Z3875⟩,⟨⟨(R u92 Z1017 92),Z5545,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u103 Z2027 103),(R Z6644 u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2991,Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,(R (R Z5798 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2320 109),Z7116,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩,⟨⟨Z308,Z5172,Z308,Z308⟩,⟨(R u93 Z1531 93),Z6046,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2523 49),Z3632⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5402 u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u35 Z1827 35),(R Z6422 u108 108),(R u35 Z1827 35),(R u35 Z1827 35)⟩,Z2768,Z4026⟩,⟨⟨Z1095,(R (R Z5581 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2067,Z6696,Z2067,Z2067⟩,Z3030,Z4394⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1395 92),(R (R Z5849 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2356 109),Z7540,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩,⟨⟨Z363,(R (R Z5218 u56 56) u120 120),Z363,Z363⟩,⟨(R u93 Z1580 93),Z6120,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2556 113),Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5455,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6470,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2828,Z4150⟩,⟨⟨Z1140,Z5644,Z1140,Z1140⟩,⟨Z2158,(R Z6806 u68 68),Z2158,Z2158⟩,Z3054,Z4494⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4898 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5939,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2411 109),Z7761,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3465⟩,⟨⟨(R Z402 u68 68),(R (R Z5273 u56 56) u120 120),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6194 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2614 113),Z3800⟩,⟨⟨Z933,(R (R Z5499 u56 56) u120 120),Z933,Z933⟩,⟨Z1963,Z6564,Z1963,Z1963⟩,Z2959,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1167,(R (R Z5703 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u35 Z2209 35),(R Z6846 u68 68),(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u109 (R u93 Z3141 93) 109),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1229,(R (R Z5747 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u45 Z2299 45),(R Z6975 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3265 64)⟩,⟨⟨Z290,Z5135,Z290,Z290⟩,⟨(R u29 Z1501 29),(R Z6012 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3566⟩,⟨⟨(R Z692 u16 16),(R Z5343 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),(R Z6374 u108 108),(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,(R Z2679 u120 120),Z3889⟩,⟨⟨(R u92 Z1026 92),Z5554,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,Z2996,Z4336⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4784 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1327,(R (R Z5807 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z7165,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u103 Z333 103),Z5180,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1535 93),Z6062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2528 49),Z3639⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5409 u20 20),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1833,Z6430,Z1833,Z1833⟩,Z2778,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z1108,Z5601,Z1108,Z1108⟩,⟨(R u45 Z2084 45),(R Z6721 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3037,Z4410⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4846,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5857 u56 56) u120 120),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2361 109),(R Z7590 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3413⟩,⟨⟨Z372,(R (R Z5231 u56 56) u120 120),Z372,Z372⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3725⟩,⟨⟨Z883,Z5467,Z883,Z883⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6478,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2832 103),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z1144,(R (R Z5649 u56 56) u120 120),Z1144,Z1144⟩,⟨(R Z2183 u108 108),(R Z6821 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3060,Z4510⟩⟩,⟨⟨⟨Z244,(R (R Z5069 u56 56) u120 120),Z244,Z244⟩,⟨(R u29 Z1483 29),(R (R Z5964 u68 68) u74 74),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7825 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3495⟩,⟨⟨Z466,(R (R Z5299 u56 56) u120 120),Z466,Z466⟩,⟨Z1723,(R Z6210 u74 74),Z1723,Z1723⟩,(R Z2649 u56 56),Z3818⟩,⟨⟨(R Z960 u20 20),(R (R Z5504 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1971,Z6608,Z1971,Z1971⟩,Z2973,(R Z4254 u20 20)⟩,⟨⟨Z1181,Z5714,Z1181,Z1181⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z6864 u68 68) u108 108),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3158,(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4714 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1239,(R (R Z5757 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u45 Z2312 45),Z7029,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3271 64)⟩,⟨⟨Z295,Z5145,Z295,Z295⟩,⟨(R u29 Z1505 29),(R Z6020 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3591⟩,⟨⟨(R u80 Z712 80),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u35 Z1819 35),Z6390,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u113 Z2708 113),Z3994⟩,⟨⟨(R Z1038 u68 68),(R (R Z5568 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z2052 u39 39),Z6674,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3005,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4792 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1348 92),(R (R Z5813 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2329,(R Z7308 u75 75),Z2329,Z2329⟩,Z3352⟩,⟨⟨(R u103 Z346 103),Z5186,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1555 29),Z6078,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49),Z3645⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1837,Z6438,Z1837,Z1837⟩,(R Z2782 u120 120),Z4122⟩,⟨⟨Z1119,Z5606,Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z6738 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3044,Z4434⟩⟩,⟨⟨⟨(R (R (R Z139 u68 68) u75 75) u99 99),Z4862,(R (R (R Z139 u68 68) u75 75) u99 99),(R (R (R Z139 u68 68) u75 75) u99 99)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5864 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2365 109),Z7649,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3454⟩,⟨⟨(R u80 Z381 80),Z5253,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1595 93),Z6154,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 (R u35 Z2587 35) 49),Z3756⟩,⟨⟨Z920,Z5475,Z920,Z920⟩,⟨Z1940,(R Z6542 u108 108),Z1940,Z1940⟩,(R u113 Z2921 113),Z4194⟩,⟨⟨Z1148,(R (R Z5676 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z2187 u74 74),(R Z6826 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u64 Z3069 64),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨Z255,(R (R (R Z5084 u20 20) u56 56) u120 120),Z255,Z255⟩,⟨(R u93 Z1487 93),(R Z5980 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 Z2452 64),Z7849,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3501⟩,⟨⟨Z524,(R (R Z5307 u56 56) u120 120),Z524,Z524⟩,⟨(R Z1737 u33 33),(R Z6218 u74 74),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R (R Z2653 u20 20) u56 56),Z3825⟩,⟨⟨Z970,Z5526,Z970,Z970⟩,⟨Z1975,Z6616,Z1975,Z1975⟩,Z2979,(R Z4278 u20 20)⟩,⟨⟨Z1196,Z5732,Z1196,Z1196⟩,⟨Z2243,(R Z6876 u68 68),Z2243,Z2243⟩,(R Z3206 u128 128),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1252 u120 120),(R (R Z5783 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2316 109),Z7108,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z299,Z5158,Z299,Z299⟩,⟨(R u29 Z1510 29),(R Z6034 u74 74),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2518 113),Z3614⟩,⟨⟨(R Z747 u16 16),(R Z5383 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u35 Z1823 35),Z6410,(R u35 Z1823 35),(R u35 Z1823 35)⟩,Z2734,Z4009⟩,⟨⟨(R u93 Z1076 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2060 103),Z6682,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3020,Z4370⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4809 u56 56) u120 120),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1380,Z5845,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z7493,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩,⟨⟨Z356,(R Z5203 u20 20),Z356,Z356⟩,⟨(R u29 Z1565 29),Z6092,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2552 113),Z3672⟩,⟨⟨(R u80 Z827 80),(R (R Z5427 u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),Z6454,(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,(R Z2786 u120 120),Z4136⟩,⟨⟨Z1133,Z5622,Z1133,Z1133⟩,⟨Z2150,(R (R (R Z6772 u68 68) u75 75) u108 108),Z2150,Z2150⟩,Z3049,Z4466⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R (R Z5869 u56 56) u120 120),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2395 45),(R Z7748 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3460⟩,⟨⟨(R u80 Z388 80),Z5263,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u80 Z1640 80),(R Z6182 u74 74),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨Z927,Z5479,Z927,Z927⟩,⟨Z1948,Z6550,Z1948,Z1948⟩,(R u113 Z2939 113),Z4210⟩,⟨⟨Z1158,(R (R Z5698 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u35 Z2198 35),(R Z6842 u68 68),(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u92 Z3093 92),Z4546⟩⟩,⟨⟨⟨Z267,(R (R Z5098 u56 56) u120 120),Z267,Z267⟩,⟨(R u93 Z1491 93),(R Z5992 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2482 u108 108) u128 128),Z3528⟩,⟨⟨Z618,(R Z5313 u20 20),Z618,Z618⟩,⟨Z1754,(R Z6246 u75 75),Z1754,Z1754⟩,Z2668,Z3854⟩,⟨⟨Z985,Z5537,Z985,Z985⟩,⟨(R u103 Z2019 103),(R Z6632 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2986,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z1201,Z5736,Z1201,Z1201⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,Z3211,Z4670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22349 ok22349)
