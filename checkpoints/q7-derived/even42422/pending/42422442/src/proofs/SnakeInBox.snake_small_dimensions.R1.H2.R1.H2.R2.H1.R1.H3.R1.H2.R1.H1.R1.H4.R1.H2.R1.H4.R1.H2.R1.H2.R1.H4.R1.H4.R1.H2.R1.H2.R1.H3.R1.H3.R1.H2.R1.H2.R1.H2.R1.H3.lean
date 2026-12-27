import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506487) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 1135030259721961539) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674953) (lf 8855355995265201438784) (lf 15369674953) (lf 15369674953)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 12819243183) (lf 117659421818926) (lf 12819243183) (lf 12819243183)) (node (lf 14027432139) (lf 972858889278283796) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873069) (lf 7674737329858134196246) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 85767141785628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 972891879123910736) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 9002839867066505691184) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095695) (lf 1008901984982138926) (lf 12819095695) (lf 12819095695)) (node (lf 1548467) (lf 105558351282216) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 9076545756577952743432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 117661167575174) (lf 698134917183275016) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908965) (lf 8560117990604973473806) (lf 1908965) (lf 1908965))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695672361) (lf 112162400469046) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322848423588720623686) (lf 1044920335768289302) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 9298240007368015970476) (lf 6789194542823244169252) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84023517546408279781031942) (lf 783713201077731358) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730988573316399126) (lf 7822284264148849655836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 5239505895649074839560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 8707908139066776682552) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 954863182198366262) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 7379508371979579588652) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 9002902895471056437256) (lf 6241820749) (lf 6241820749)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 11543085096) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 698139315498287116) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 8707655917696434176020) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105863866925062) (lf 11678277678) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131954281685164) (lf 13422411848) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192777) (lf 891803996086911014) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161841) (lf 9002947946860493013028) (lf 7584161841) (lf 7584161841))) (node (node (lf 5973155861) (lf 1080950779504255006) (lf 5973155861) (lf 5973155861)) (node (lf 9076653869361651826838) (lf 8855247890182446678046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 9002650693891923230728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577667257) (lf 8707836094666878156880) (lf 16577667257) (lf 16577667257))) (node (node (lf 1026915284114751620) (lf 1008911880586788928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592311) (lf 963864884029276204) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 6051171644292049518604) (lf 1826911) (lf 1826911)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 105564659515436) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 747682759824424974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 6493992586751244533782) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 117661971955796) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 1107982275759226928) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606868) (lf 783720904101576748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 9298077834343338311710) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 6125057697579801018376) (lf 14564384981) (lf 14564384981)) (lf 139104597409980)) (node (node (lf 1035923583015338118) (lf 117658683621454) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 6494001588452941152268) (lf 15101321433) (lf 15101321433)) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 10469310492) (lf 57728186064937) (lf 57728186064937)) (node (lf 116561924391044) (lf 7822338331533634011208) (lf 116561924391044) (lf 116561924391044)) (node (lf 1925283) (lf 6051207674188580175886) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3195253) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (node (lf 15906513101) (lf 1062934734143586324) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823949) (lf 8560226081394077073430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248516) (lf 864776894858919964) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424645268) (lf 7379472334386467536924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 1107999867945271376) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 8560181059691454447664) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100797085) (lf 819754099167117364) (lf 15100797085) (lf 15100797085)) (node (lf 1564843) (lf 1008916274136809512) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 7969786148149640167432) (lf 1827027) (lf 1827027)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 6493929535256949604372) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 123157516910646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12322848423588720590862) (lf 747687708499165220) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974503) (lf 8560081973902582349860) (lf 1974503) (lf 1974503))) (node (node (lf 963870386419851410) (lf 864780749256523806) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 7305541231908302716936) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023607) (lf 8707800060372300988486) (lf 2023607) (lf 2023607))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 8707800026287440527368) (lf 6241755165) (lf 6241755165)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 12885426216) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013063) (lf 792718755963994124) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892551) (lf 8707691946493453205524) (lf 1892551) (lf 1892551))) (node (node (lf 95668115988618) (lf 12215148598) (lf 95668115988618) (lf 95668115988618)) (node (lf 7717953587) (lf 138551887888456) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078755400) (lf 1044926383417786406) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177937) (lf 8707908128071660404772) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056277933637652) (lf 94562496643112) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 31339772813353) (lf 7527091324072197799966) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 9003074071839315427408) (lf 15638143161) (lf 15638143161))) (node (node (lf 30239724199943) (lf 1135012670153392192) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 7379517380278345973806) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 8707502790911056789516) (lf 6376054863) (lf 6376054863)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 116559775957036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 972862741193359374) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 6789149499130388987926) (lf 16175145161) (lf 16175145161))) (node (node (lf 1946329093) (lf 15033720928) (lf 1946329093) (lf 1946329093)) (node (lf 93091568025196665124454420) (lf 123159664394326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 1044936279022436408) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 8707800042780114944038) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12684861589) (lf 900814494413422636) (lf 12684861589) (lf 12684861589)) (node (lf 499763) (lf 810742494416699432) (lf 499763) (lf 499763)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (lf 2023647)) (node (node (lf 31338833174565) (lf 138549404860494) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575601) (lf 9298113875234985246772) (lf 12953575601) (lf 12953575601)) (node (lf 15101272273) (lf 8707610877302113878028) (lf 15101272273) (lf 15101272273)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8855401035659521736776) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 6125057700878335901710) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3211639) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 12080234548) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 747682760361295894) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 9003056025554968707094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 85767142006812) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 7379481341585722294300) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1108004265991782488) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8560262124484747264048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033680028) (lf 918833285130903604) (lf 15033680028) (lf 15033680028)) (node (lf 1400987) (lf 117653516173352) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 109961766567966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 891797947497889800) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 8707538824106122330132) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 109962102112323) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 112163071557696) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 891802894427799588) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957100691630) (lf 8707691955289546227748) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 1543675913) (lf 918821190502998046) (lf 1543675913) (lf 1543675913)) (node (lf 135801968418983) (lf 6420241643651337650206) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 9076428662987640897544) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 8707836089169320017990) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044227608610) (lf 900825489529700416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980123837) (lf 8855301941074556616748) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 9002983960264349253640) (lf 16980386013) (lf 16980386013)) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 14227767336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 972862741059141644) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8707754996888236507156) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 828759098861748272) (lf 132506252353737) (lf 132506252353737)) (node (lf 16174948529) (lf 7674638259462424887334) (lf 16174948529) (lf 16174948529))) (node (node (lf 237595) (lf 105564055535656) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 7527172388865490616350) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 8707529810309797806088) (lf 6510288983) (lf 6510288983)) (node (lf 135255501242552) (lf 9076843038133824847960) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 88859811084653856798556166) (lf 112161125417036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 9298077843139431333934) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 6493929530858903093260) (lf 1843423) (lf 1843423)) (lf 3211559))) (node (node (node (lf 4899282953) (lf 3514795) (lf 4899282953) (lf 4899282953)) (node (lf 11142112670088899641358) (lf 138550008840236) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128656552321162) (lf 1107970730014720014) (lf 128656552321162) (lf 128656552321162)) (node (lf 1925291) (lf 8560081966206000955414) (lf 1925291) (lf 1925291))) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 936857584546742342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 8707908129171172032550) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 94563234840616) (lf 516139) (lf 516139)) (node (lf 778333) (lf 9076536749378697986056) (lf 778333) (lf 778333)) (lf 8389533761)) (node (node (lf 26940786663433) (lf 1080980466318344259) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 8855355989767643299894) (lf 12953526449) (lf 12953526449)) (node (lf 827459) (lf 8560081960708442816524) (lf 827459) (lf 827459)) (lf 3375413)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 10469621788) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 963886874261880910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 8560027918612425900046) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997285959254020) (lf 3309943) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523139655) (lf 936833944711200790) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127393965) (lf 7674593222366639472676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 1008892084880957468) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 810733700068573212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1099008061853302892) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684411689229664342) (lf 7969885253729721565240) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 15033958556) (lf 1080962874132160564) (lf 15033958556) (lf 15033958556)) (node (lf 4362575917) (lf 783720898397323308) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3359055) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 117658348077086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852041) (lf 1062934733338279944) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 6789149498030877360148) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192783) (lf 1062939682415673380) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 8707755005684329529380) (lf 7584194641) (lf 7584194641))) (node (node (lf 5972877321) (lf 963859941058854942) (lf 5972877321) (lf 5972877321)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 6789041405042750504968) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896665) (lf 9003056051943247773766) (lf 16577896665) (lf 16577896665))) (node (node (lf 99517413499013) (lf 105558351306816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 8855337969871575646252) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9076842994153359736840) (lf 14832803997) (lf 14832803997)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 16912449576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 1107970729880502284) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 8707836061681529323540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 14362001486) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 972874286937866288) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 9002803832771928522790) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269907) (lf 131952334995496) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 9298059819944828796958) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 7674521149379438624776) (lf 5973385289) (lf 5973385289)) (node (lf 8389566573) (lf 9076861061328427384936) (lf 8389566573) (lf 8389566573))) (node (node (lf 127005875364007) (lf 1008918473160097859) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564855) (lf 7822284277342989189172) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 7674584201973245181964) (lf 1826975) (lf 1826975)) (lf 3326247))) (node (node (node (lf 109960357789828) (lf 3211625) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155303) (lf 109962840309806) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493458444) (lf 792718756500865044) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722466349) (lf 7674674279463350894614) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 89620666974236) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 6420178592157042720796) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 1044943973456347206) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549875) (lf 7674674293757002055728) (lf 16980549875) (lf 16980549875))) (node (node (lf 86441664369572064459407374) (lf 864786790463569966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417819) (lf 900815587817930792) (lf 417819) (lf 417819)) (node (lf 778323) (lf 7674593206973476683784) (lf 778323) (lf 778323)) (lf 211114554949696)) (node (node (lf 57727112241161) (lf 1080981569252753494) (lf 57727112241161) (lf 57727112241161)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8707754992490189996044) (lf 1892581) (lf 1892581)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369674957) (lf 9298077853035035983936) (lf 15369674957) (lf 15369674957)) (node (lf 1990887) (lf 5534689832924518449166) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 11879702671) (lf 123156980039726) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323595) (lf 972862741596012564) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 7969885235038023893014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954848892909928580) (lf 819744752848519196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759956) (lf 954848888546983964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449557) (lf 1044949473161969744) (lf 16443449557) (lf 16443449557)) (node (lf 16980549861) (lf 9076626843361478115376) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014031999119) (lf 1080959575597277230) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 109956397858856) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 6789194527430081380360) (lf 1827037) (lf 1827037)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 138548935098396) (lf 26941055131685) (lf 26941055131685)) (node (lf 126457260597382) (lf 698136016694919176) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638241445) (lf 7969885230639977381902) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3375485) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446957) (lf 12214452278) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 1062934734277804054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 7305703376888051138596) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 7822320292945868685340) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 5534653800828964536328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880247) (lf 9076861034940148318264) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 963870386754863158) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9076689871766028861448) (lf 8389369941) (lf 8389369941)) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 11677319208) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 698140415009931276) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 7305739396888977145876) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292552) (lf 891803993939427366) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129454063665) (lf 9076734923155465437220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155849) (lf 1134996726899245086) (lf 5973155849) (lf 5973155849)) (node (lf 9076653868811560468630) (lf 9297969747952281223198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 5534689829625983565832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 8707908152260916215888) (lf 16443580633) (lf 16443580633))) (node (node (lf 1026919682161262724) (lf 1008911876090257472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592303) (lf 8855392013067104190508) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 6124958620587021942796) (lf 6510338135) (lf 6510338135)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 109962706092076) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 792718756098211854) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 7674584207470803320854) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946329107) (lf 14227767363) (lf 1946329107) (lf 1946329107)) (node (lf 93089501971846011145191444) (lf 123159530176596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 8707691956389057855526) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526453) (lf 963857187447881758) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 6493992579054663139336) (lf 15101272279) (lf 15101272279)) (lf 139104597278908)) (node (node (lf 1035927981061849222) (lf 117653516173379) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 7822338320538517733428) (lf 4362543153) (lf 4362543153)) (node (lf 15101321425) (lf 7305658327697637818380) (lf 15101321425) (lf 15101321425)) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 94568469331996) (lf 57727649128457) (lf 57727649128457)) (node (lf 125358017413252) (lf 963880277192065096) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990819) (lf 6124994650483552600078) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 105565196386356) (lf 11745419407) (lf 11745419407)) (node (lf 14027432077) (lf 1098963531162615828) (lf 14027432077) (lf 14027432077)) (node (lf 132507057823917) (lf 8707800033984021921814) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 900809546141335580) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1044953871208480856) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 8707755012281399296048) (lf 16443547829) (lf 16443547829))) (node (node (lf 15101075615) (lf 819754092724666420) (lf 15101075615) (lf 15101075615)) (node (lf 1564827) (lf 1080976068271767592) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 8560081958509419560968) (lf 1827019) (lf 1827019)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 98966650126366) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852103) (lf 747682759421771784) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 6789077440436839301140) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678120) (lf 131953610063926) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12322848423038629232654) (lf 792723704772952100) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974447) (lf 7674674287159932289060) (lf 1974447) (lf 1974447))) (node (node (lf 963870385950048390) (lf 864777994370547742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 7969624018563054534664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 9002947965552190685254) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 1080963973643788342) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 9076734907762302648328) (lf 8389369885) (lf 8389369885)) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3490133) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 13422362664) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 828747552983023628) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892519) (lf 9076626827968315326484) (lf 1892519) (lf 1892519))) (node (node (lf 95668115988614) (lf 12214362166) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282405043) (lf 13690847308) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1062940781927301158) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177905) (lf 9076861023945032040484) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261056277933637640) (lf 98966985670696) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 3825655861) (lf 819741998834958366) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 7674512142180183867400) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306680024) (lf 9076861048134287851600) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 56628540203047) (lf 1135012667535679552) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 819750794927980590) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 6789068428839538032652) (lf 6376054815) (lf 6376054815)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112670088899674150) (lf 117659287601196) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 7181295691) (lf 1044920335231418382) (lf 7181295691) (lf 7181295691)) (node (lf 1080992019110461640) (lf 7969741119849947774998) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3557007381) (lf 15033172035) (lf 3557007381) (lf 3557007381)) (node (lf 93091568025198314593222676) (lf 131955757547606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1062950677531951160) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 8560262118987189125158) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 864785690750451752) (lf 499755) (lf 499755)) (node (lf 14564368585) (lf 7969732104954111623176) (lf 14564368585) (lf 14564368585)) (lf 2023615)) (node (node (lf 22542605918217) (lf 138546787237955) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 9298239976024551850036) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714764496) (lf 6789194529629104635916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 105563585773596) (lf 3154468875) (lf 3154468875)) (node (lf 47834058006599) (lf 9298122893429356281928) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 6493992582353198022670) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3228023) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189365801) (lf 116560312827956) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 792718756635082774) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 9076861016248450646038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 954852741669879836) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 6715425576528734748700) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254355) (lf 1062977065811017832) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 8707836077074692112432) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188507292) (lf 98961281540148) (lf 123158188507292) (lf 123158188507292)) (node (lf 855787295240175770) (lf 1080980466318344232) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 7969822176946659196936) (lf 1663131) (lf 1663131)) (lf 3227913))) (node (node (node (lf 1122437) (lf 3457357) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651620) (lf 112160789856286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 936833943771676680) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 6493992585651732906004) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607919) (lf 12885540928) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 936838892849070116) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 9002839860469435924516) (lf 1974385) (lf 1974385))) (node (node (lf 3825393685) (lf 86866653634590) (lf 3825393685) (lf 3825393685)) (node (lf 135801968418967) (lf 6641602572536254922782) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 6051171642093026263048) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 9002983994349209714758) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 918839888039215168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 7527172396562072010796) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 9076770936559321677832) (lf 15101304989) (lf 15101304989)) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 14362001448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564335817) (lf 1044920335097200652) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 9076689878363098628116) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 828759096714264624) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 7969786164642314584102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253979) (lf 109962102112296) (lf 253979) (lf 253979)) (node (lf 35737953542185) (lf 900806792127774750) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 6493929528659879837704) (lf 5973401673) (lf 5973401673)) (node (lf 134155989614776) (lf 9003074076237361938520) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 88859811120682653817520134) (lf 112155421147203) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 7084369478396991160372) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 6125057699778824273932) (lf 15101321375) (lf 15101321375)) (lf 3227943))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 698140415546802196) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8707655918795945803798) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623764) (lf 972886381565771846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724936101522781798484) (lf 9003056034351061729318) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960965571011592206) (lf 810743594935025710) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 1080958476085461032) (lf 516123) (lf 516123)) (node (lf 761939) (lf 6494001586253917896712) (lf 761939) (lf 761939)) (lf 8389402689)) (node (node (lf 57727649128487) (lf 1135023665269669972) (lf 57727649128487) (lf 57727649128487)) (node (lf 869299194305118384) (lf 9298077847537477845046) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827427) (lf 7674737324360576057356) (lf 827427) (lf 827427)) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 116558702215196) (lf 15772000427) (lf 15772000427)) (node (lf 98531217785703672605851654) (lf 1008923970718318670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 6494001589552452780046) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797112474035109892) (lf 3342711) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523106831) (lf 972859988789911574) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 7969741127546529169444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47830836371475) (lf 1080949679992627228) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 7822230220953321111580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1108015258624950299) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684411689229664310) (lf 8560181064089500958776) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 303139) (lf 864791194952532022) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 7969885227341442498568) (lf 6510321741) (lf 6510321741)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 123155906297886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 1098963530357309448) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 6789194534027151147028) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863536651) (lf 1335336) (lf 43433863536651) (lf 43433863536651)) (node (lf 131953275027628) (lf 131954281152576) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1107975678689460260) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194609) (lf 7969930278730879074340) (lf 7584194609) (lf 7584194609))) (node (node (lf 5973155863) (lf 963857187447791646) (lf 5973155863) (lf 5973155863)) (node (lf 9076653869361651925158) (lf 8855211861385427648542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 7305550239107557474312) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 9076843028238220197958) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 9298059827641410191404) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9003074032256896827400) (lf 16980353229) (lf 16980353229)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564270217) (lf 698139315632504846) (lf 14564270217) (lf 14564270217)) (node (lf 13282128667113555558440) (lf 8707908119275567382548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 639011) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 15033172046) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1044931880975925296) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076590809066900946982) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 138549404860456) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 918821190637289502) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288969) (lf 7969669054559328321544) (lf 6510288969) (lf 6510288969)) (node (lf 8389566557) (lf 9076897092324469669996) (lf 8389566557) (lf 8389566557))) (node (node (lf 127005338427527) (lf 1080976068271767619) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 8855301945472603127860) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 109960357789828) (lf 3228009) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386380) (lf 828747553519894548) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68726792233005) (lf 7969822184643240591382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 85766403588124) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 6641539521041959993372) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416787) (lf 1062958374113345606) (lf 16443416787) (lf 16443416787)) (node (lf 16443662549) (lf 7969822198936891752496) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546511) (lf 900815587818102830) (lf 10671546511) (lf 10671546511)) (node (lf 1007667) (lf 864790088797028392) (lf 1007667) (lf 1007667)) (node (lf 778315) (lf 7969741112153366380552) (lf 778315) (lf 778315)) (lf 3162371)) (node (node (lf 31339370061861) (lf 1080981565829988419) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295867593) (lf 7527172407557188288576) (lf 14295867593) (lf 14295867593)) (node (lf 1925349) (lf 8560262104693537964044) (lf 1925349) (lf 1925349)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 1135039055815114819) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295867525) (lf 1080969471202017344) (lf 14295867525) (lf 14295867525)) (node (lf 1892515) (lf 6789068429939049660430) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 131953073193006) (lf 11745452199) (lf 11745452199)) (node (lf 15906480331) (lf 972858891627593748) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 8560181045397803286550) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248530) (lf 819740898585133084) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 6641602571436743295004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368533) (lf 1062963871671484496) (lf 14564368533) (lf 14564368533)) (node (lf 16980549845) (lf 7674737344151785357360) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140077751713934) (lf 1135002774548742190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 954873077803057192) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 7305703361494888349704) (lf 1810643) (lf 1810643)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 10603528222) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575462789254) (lf 698139315229851656) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446953) (lf 116560447045686) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322785372643846045710) (lf 1098963531296833558) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298240007367613317292) (lf 7674638258362913259556) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 819742003734659206) (lf 810734798842003486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 9298077833243826683932) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 6124949611188743929864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023655) (lf 7969930297422576746566) (lf 2023655) (lf 2023655))) (node (node (lf 1368227) (lf 963870381587324982) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 810742496161595436) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7969930263337716285448) (lf 6241820701) (lf 6241820701)) (lf 3375385))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 12080021544) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 738675560435449868) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 7674674278363839266836) (lf 15638257831) (lf 15638257831))) (node (node (lf 86871016292486) (lf 12080930868) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 936839992360697894) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7583965233) (lf 8560262117887677497380) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261038683465875464) (lf 1134993975838007326) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515577) (lf 7084369466302363254814) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 6493920521460625080328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580601) (lf 9003056057440805912656) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8855401020266358947884) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 7305550241306580729868) (lf 6510338127) (lf 6510338127)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 891797947900542990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 8707601875600417259542) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 131955623329876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 936849887965347896) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 9002839861568947552294) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897460) (lf 8265105202209998159902) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564384969) (lf 6789140484234552836104) (lf 14564384969) (lf 14564384969)) (lf 139104060407996)) (node (node (lf 8486322024707295297670) (lf 123156241842254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 8855355988668131672116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961617) (lf 7969741114352389636108) (lf 123709890961617) (lf 123709890961617)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 95667980976156) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358554284164) (lf 1080973869248528456) (lf 125358554284164) (lf 125358554284164)) (node (lf 1089999768121016482) (lf 6789077437138304417806) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819226767) (lf 109963242962996) (lf 12819226767) (lf 12819226767)) (node (lf 130306960662733) (lf 738675561106538518) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 8707836062781040951318) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 918820090991370268) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796967) (lf 6641611578635998052380) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416725) (lf 1062968269717995608) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 7969930285327948841008) (lf 16443416757) (lf 16443416757))) (node (node (lf 15101075613) (lf 864790095440904244) (lf 15101075613) (lf 15101075613)) (node (lf 1466539) (lf 1135019264605519912) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 8707655911099364409352) (lf 1826971) (lf 1826971)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 100066161770526) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874311) (lf 792718755695558664) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 7674521155976508391444) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124835161333661736) (lf 138550679928886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 828752501791981604) (lf 1712209) (lf 1712209)) (node (lf 1925295) (lf 7969822192339821985828) (lf 1925295) (lf 1925295))) (node (node (lf 963870386419851398) (lf 900809546275553310) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669463) (lf 774706000279437342) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 8559919828922833928200) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 9076734941847163109446) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078370853) (lf 1135007172595253302) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 8560262102494514708488) (lf 15101305045) (lf 15101305045)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 13690830888) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 891797947766325260) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 7674737328758622568468) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 12886237248) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1098969578946330662) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145169) (lf 6789194543922755797030) (lf 16175145169) (lf 16175145169))) (node (node (lf 1261056277933621256) (lf 100059182333987) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 35737953558569) (lf 8264961087021922041886) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 7969660047360073564168) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306679992) (lf 8707908156658962727000) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88858040197222780681601030) (lf 109962102161480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 8855337970971087274030) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 7969660049559096819724) (lf 6375989279) (lf 6375989279)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 11142049619144025096206) (lf 123156845821996) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 15772262603) (lf 1062934733740933134) (lf 15772262603) (lf 15772262603)) (node (lf 1941739) (lf 6789194535126662774806) (lf 1941739) (lf 1941739))) (node (node (lf 5704491029) (lf 16107462768) (lf 5704491029) (lf 5704491029)) (node (lf 101716973740197) (lf 138552827412566) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711230546) (lf 1098979474550980664) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329415221) (lf 8707836071577133973542) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 94568939372588) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 900814488306286632) (lf 1007677) (lf 1007677)) (node (lf 15101272265) (lf 8560027915313891016712) (lf 15101272265) (lf 15101272265)) (lf 16510599358)) (node (node (lf 57727112241189) (lf 963886874261880899) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 7896107283534492270646) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 7305703363693911605260) (lf 843877) (lf 843877)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 109961632350236) (lf 7181033515) (lf 7181033515)) (node (lf 56630687948871) (lf 1135019264605536332) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 6789140487533087719438) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 828747553654112278) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 6494001601647080685604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659591) (lf 954848888547205148) (lf 5838659591) (lf 5838659591)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1099005862830047336) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 9076861030542101807152) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123158188507292) (lf 954862087988478004) (lf 123158188507292) (lf 123158188507292)) (node (lf 1548349) (lf 1008923970718318632) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 8560117987306438590472) (lf 999920077649821850) (lf 999920077649821850)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 10603839518) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 972862740790706184) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 7674584206371291693076) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 10469531676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 972867689868099620) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194665) (lf 7674737337554715590692) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877333) (lf 954852741804097566) (lf 5972877333) (lf 5972877333)) (node (lf 105015642742935) (lf 7379472335485979164702) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 6124958618387998687240) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 9076770970644182138950) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414891845003001860) (lf 918839882200670272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 900814488709169196) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8707908112678497615880) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 15033172008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638077641) (lf 1062934733606715404) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 8560226080294565445652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 13690830883) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 138552156323916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 891809493645049904) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856689) (lf 8560081975002093977638) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286299) (lf 116559171977256) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 7896107270340352737310) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 6789077433839769534472) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 9076861052532334362712) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 819754093462863924) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 6493992581253686394892) (lf 1827031) (lf 1827031)) (lf 3260711))) (node (node (node (lf 9195012228) (lf 3309923) (lf 9195012228) (lf 9195012228)) (node (lf 97318524510351) (lf 100067235512366) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 738675560972320788) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 9076590800270807924758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 734173611149213724) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 711654505716105244) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 972886379418288198) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936101522781798452) (lf 9076861025044543668262) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10551960982613777399830) (lf 819750794189783086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 1135001672419213352) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 6789149491433807593480) (lf 761931) (lf 761931)) (lf 7584096321)) (node (node (lf 31338833174537) (lf 1135023662652096579) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 1135007169977630774) (lf 581699) (lf 581699)) (node (lf 843843) (lf 7969885229540465754124) (lf 843843) (lf 843843)) (lf 3424565)))) (node (node (node (node (lf 729663413244969092) (lf 3547567) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 96767426125872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 43435743043599) (lf 972862741730230294) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167084) (lf 8560036937906308562980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832446984211) (lf 1134992876326379548) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 9297969746852769595420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1108015261108060268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 8560226100085774745656) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 319523) (lf 864791188510081078) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 8855220876281263800364) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 8560181037701221892104) (lf 8389402717) (lf 8389402717)) (lf 3162383))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 131951999451166) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 1107970729612066824) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7305703368091958116372) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 11544059948) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880044) (lf 138551351017536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 792724804284579878) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 8560226089090658467876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825377289) (lf 1008895937332641822) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 7084360459103108497438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 8559928836122088685576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 9076861042636729712710) (lf 16577798361) (lf 16577798361))) (node (node (lf 810742502000967812) (lf 963875884313002048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091037) (lf 8265060173910305767468) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9076861008551869251592) (lf 14832738461) (lf 14832738461)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 698140415144149006) (lf 15638012041) (lf 15638012041)) (node (lf 13282160193960348811304) (lf 9076843000750429503508) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 16107044942) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 1062946279485440048) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 7674674288259443916838) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 138546787147816) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 7896125284738862252062) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438565960) (lf 8559964864919107715080) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 114852565098911132447113276)) (node (node (lf 819750800901554310) (lf 116553870327875) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564847) (lf 7527172400960118521908) (lf 1564847) (lf 1564847)) (node (lf 6510288977) (lf 8560027917512914272268) (lf 6510288977) (lf 6510288977)) (lf 3391789))) (node (node (node (lf 13422895238) (lf 3260777) (lf 13422895238) (lf 13422895238)) (node (lf 11879702695) (lf 11677581358) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114947084) (lf 891797948303196180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 8560117995003019984918) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670533) (lf 783715955829489692) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 711654508266242076) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1098987171132375110) (lf 14295916693) (lf 14295916693)) (node (lf 16443662517) (lf 8560118009296671146032) (lf 16443662517) (lf 16443662517))) (node (node (lf 12819095703) (lf 954858784151855150) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558540946620442) (lf 954862082686615592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 8560036922513145774088) (lf 1007711) (lf 1007711)) (lf 3195139)) (node (node (lf 26940786647049) (lf 1135024764781297750) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369609417) (lf 900825483825446976) (lf 15369609417) (lf 15369609417)) (node (lf 1990885) (lf 8707836057283482812428) (lf 1990885) (lf 1990885)) (lf 3424567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 86871887822876) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358554317000) (lf 1135012667535769664) (lf 125358554317000) (lf 125358554317000)) (node (lf 1990891) (lf 7969660050658608447502) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 138550143057966) (lf 11745452175) (lf 11745452175)) (node (lf 13758980237) (lf 1044920335634071572) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091621) (lf 7969930271034297679894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 864780749122306076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 6715389547731715719196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1098992668690514000) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549813) (lf 7969885249331675054128) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313437) (lf 1135002771931029550) (lf 12953313437) (lf 12953313437)) (node (lf 1564851) (lf 963880277192015912) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 7674638242969750470664) (lf 1810587) (lf 1810587)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 698140414741495816) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941733) (lf 6124994653782087483412) (lf 1941733) (lf 1941733))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126824) (lf 117659958689846) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12322848423588720623630) (lf 1107970730551590934) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974507) (lf 7969786163542802956324) (lf 1974507) (lf 1974507))) (node (node (lf 963857191810515078) (lf 819744752982736926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091735) (lf 954848888547295260) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 6493884492663606050824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023639) (lf 8560226107782356140102) (lf 2023639) (lf 2023639))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 7822230229749414133804) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 8560226073697495678984) (lf 8389369933) (lf 8389369933)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 12214255656) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 747682759690207244) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 7969822183543728963604) (lf 2023655) (lf 2023655))) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 3557187603) (lf 131954818023496) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078771784) (lf 972868789379727398) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175177961) (lf 8707836070477622345764) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261056275651919880) (lf 94568939094056) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35737953558581) (lf 7379517371482252951582) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 6789068426640514777096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 9076843033735778336848) (lf 16443449529) (lf 16443449529))) (node (node (lf 30239724216359) (lf 1080969471201927232) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7969633027961332547596) (lf 6510338079) (lf 6510338079)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 34637770711055) (lf 11543363628) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 936833944174329870) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 6494001593950499291158) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771796639890) (lf 972878684984377400) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16309182643) (lf 8560226090190170095654) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312397) (lf 864785690951942188) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 783720896249823272) (lf 516157) (lf 516157)) (node (lf 123709622493385) (lf 7305649318299359805448) (lf 123709622493385) (lf 123709622493385)) (lf 1139544861982818492)) (node (node (lf 26940786663461) (lf 131948912164931) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575609) (lf 1135006070466002996) (lf 12953575609) (lf 12953575609)) (node (lf 15101305041) (lf 8560036924712169029644) (lf 15101305041) (lf 15101305041)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 98966515908636) (lf 1400875) (lf 1400875)) (node (lf 125358554316932) (lf 9298113886230101524552) (lf 125358554316932) (lf 125358554316932)) (node (lf 1876069) (lf 7969669057857863204878) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3162487) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 747680004065943574) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 8707908120375079010326) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838659603) (lf 89620667285532) (lf 5838659603) (lf 5838659603)) (node (lf 31339772698647) (lf 6715398554930970476572) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1098997066737025112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8560226095687728234544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12886196380) (lf 900818892459933748) (lf 12886196380) (lf 12886196380)) (node (lf 1466523) (lf 116553870327848) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 7305739390291907379208) (lf 1728715) (lf 1728715)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 7969669061156398088212) (lf 1876133) (lf 1876133))) (node (node (lf 918820095354028164) (lf 3244417) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 891802896575283236) (lf 44535523156041) (lf 44535523156041)) (node (lf 1892527) (lf 8560118002699601379364) (lf 1892527) (lf 1892527))) (node (node (lf 7896026205551422750854) (lf 900806791725080606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 918821190502776862) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 8707493781512778776584) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 8560262136579375169606) (lf 16577880279) (lf 16577880279))) (node (node (lf 88253503491431971867082756) (lf 1135007169977540662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 864785691690139692) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 8707836055084459556872) (lf 15101305037) (lf 15101305037)) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 639016) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 936833944040112140) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 8560181044298291658772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 1107976778201088038) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145137) (lf 7305703377987562766374) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269787) (lf 100066497314856) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 7379562407478526738462) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 8559955857719852957704) (lf 5973401685) (lf 5973401685)) (node (lf 135256306548920) (lf 9003056061838852423768) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 88859811120685952419553314) (lf 109956397858883) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 8855355985369596788782) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 6124994649384040972300) (lf 15101321431) (lf 15101321431)) (lf 3162407))) (node (node (node (lf 2751537157) (lf 3490145) (lf 2751537157) (lf 2751537157)) (node (lf 11142112670088899674126) (lf 131952938975276) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 13758980235) (lf 1098963530759962638) (lf 13758980235) (lf 13758980235)) (node (lf 1925323) (lf 7969786155846221561878) (lf 1925323) (lf 1925323))) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200349672429731860) (lf 1107986673805738040) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727329300533) (lf 9002983976757023670310) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 34636696838159) (lf 1080958479508570156) (lf 34636696838159) (lf 34636696838159)) (node (lf 516147) (lf 918828887084204072) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 8707601867903835865096) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 8389533793)) (node (node (lf 31339370061863) (lf 1008922871206674499) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559217) (lf 7896125297933001785398) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 7969786150348663422988) (lf 942181) (lf 942181)) (lf 3309873)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 112160655638556) (lf 11745468587) (lf 11745468587)) (node (lf 47834057990151) (lf 9298239989218691383372) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 7674584203072756809742) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 891797948437413910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 963856087936163868) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1108013062084804712) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))) (node (node (lf 15033958558) (lf 1080962877555081268) (lf 15033958558) (lf 15033958558)) (node (lf 4362575925) (lf 6715398563727063498796) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8707691939896383438856) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 116558836432926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 1044920334828765192) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 6494001592850987663380) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 10940039198) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564995961004) (lf 117660629778496) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843434569) (lf 1044925283906158628) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 8560181053094384680996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825393673) (lf 954849988058832926) (lf 3825393673) (lf 3825393673)) (node (lf 135801968320663) (lf 774706002561171486) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 6493893499862860808200) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896681) (lf 8707908146763358076998) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414894044026257412) (lf 105564055650368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 7896107278036934131756) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9003056017858387312648) (lf 16980353237) (lf 16980353237)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 16107044904) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399305) (lf 1098963530625744908) (lf 14027399305) (lf 14027399305)) (node (lf 13282160193960349040680) (lf 8707800032884510294036) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 14227767374) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 936845489918836784) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 8707655927592038826022) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302683) (lf 123156241842216) (lf 1302683) (lf 1302683)) (node (lf 3825639465) (lf 8855337962174994251806) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 7305586267904576503816) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 9003074085033454960744) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 963882476215304259) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (lf 3309863))) (node (node (node (lf 109960357789828) (lf 3178857) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702699) (lf 105564793733166) (lf 11879702699) (lf 11879702699)) (node (lf 12249124504285802504266) (lf 747682760227078164) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 7305739397988488773654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 711654507528044572) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 6346391615862070296604) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230484) (lf 1044943975603830854) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 13724904574675183108148) (lf 7305739412282139934768) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399822) (lf 864786796906020910) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 819750793317302312) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 7305658325498614562824) (lf 1007709) (lf 1007709)) (lf 211114554949728)) (node (node (lf 57728185999399) (lf 1008923970718318659) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 9298113876334496874550) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8560181039900245147660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200129735) (lf 129752774959212) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 7969822180245194080270) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232104501263) (lf 972859991139221526) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855504637150434525356) (lf 8707610890496253411364) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 89620801191966) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 819740899323330588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1108015258960576620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023667) (lf 8707836081472738623544) (lf 2023667) (lf 2023667))) (node (node (lf 352291) (lf 100060793167926) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 8707754990291166740488) (lf 6510321693) (lf 6510321693)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3539279) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 138549069316126) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098593320968) (lf 698136016963354636) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908967) (lf 7969786154746709934100) (lf 1908967) (lf 1908967))) (node (node (lf 9961448981879698046982) (lf 11543273516) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131954281685166) (lf 112163608428616) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192781) (lf 828753601303609382) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 8707800041680603316260) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972860937) (lf 1008893184392585246) (lf 5972860937) (lf 5972860937)) (node (lf 9076626847213796245654) (lf 810734799580200990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 8707502788712033533960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798329) (lf 8560262142076933308496) (lf 16577798329) (lf 16577798329))) (node (node (lf 1026919682631049378) (lf 963875879145463872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 5534662810227242549260) (lf 16980353181) (lf 16980353181)) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349415) (lf 100067101294636) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 738675560569667598) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960214593576) (lf 9076861015148939018260) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161436819) (lf 639043) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 16912449614) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1098975076504469552) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 7969822193439333613606) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478020865789331144716) (lf 783720896249823267) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 8855355976573503766558) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 8707538817509052563464) (lf 123709622509781) (lf 123709622509781)) (lf 139104597410012)) (node (node (lf 1035927981531652258) (lf 117653516173347) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1564831) (lf 7822320306140008218676) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 8707601870102859120652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325))) (node (node (node (lf 13422895236) (lf 3309929) (lf 13422895236) (lf 13422895236)) (node (lf 105015240155279) (lf 116559910174766) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285802504204) (lf 936833944576983060) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057873101) (lf 8707691947592964833302) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136348821) (lf 783712101566103580) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 810733698323644444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 1107994370387132486) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 8707691961886615994416) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966579351) (lf 963865983540813870) (lf 14966579351) (lf 14966579351)) (node (lf 1564861) (lf 864791188308672552) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 8707610875103090622472) (lf 680011) (lf 680011)) (lf 3219847)) (node (node (lf 57727649128485) (lf 1135024762163740739) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758963845) (lf 8855337980866691924032) (lf 13758963845) (lf 13758963845)) (node (lf 1876131) (lf 8707908114877520871436) (lf 1876131) (lf 1876131)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p30333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ba85ec1391d7542462828621212142ee0fa82071d3241ec75250198c76406285cc66d0d3d42de19581e2a16b19b435850b38d8e18fc35850b1a1264292857c7491fa2421475d50ad9026226c38d830b03c542ae36386b0a10f3af47d89086a153190c6598073027204fc00f90551cc638d42228621081a102c21284df0a16121c29c85949ff318847fc50a78f5e1eea10ec21d072542960a18ebaa147067431d831503a542662268422a10f3af475a9099210d424601e9090a143067431e81d2a13b19147e850998092424c03987971026226c84c8ec30c72427418587431d821b6c38d509da12e427474c5099a12e3a6484c8e63213a0cac09b8eaaa13f229c43585dea13b191484dc1a503c5426632281a5066e078a84bc049212601cc3ca88670fae1e5c409882907ea067431e873d1d86414c0e98e630616425a849c01f0046424a84bc63d07ea1e5c4098829083a1444094909587be17643b650939c6a1414310909188b21032847c26303a1421e84190871d321cfc845508d84ba0332845ceb50c7a067475d80491d8641f4413881f10ce227c3eb878f03a601cc1858315027e007c82a8e631c6a059c06a8f91016e04ac0bf84fd0a79422630386b0a10f3aec32290831fa2421609c8e62a1073aec840c1431d5541fe0b38035016d41f61fa86390a2a107283dc27d1f9941e613e81e0a0ef209c433887f0ca9416682c87d8a0eb002431590738a061032838c13f1c6941be0b3906d8012004c124c505020508fe124823f072541ae08b841ca0d304dc73145078012004c283906785f2041a832c8670fad418e308865a8a8b385c0bd81288a87150c2c485449f2b01a47ca506189be150282fc6dd0c56183282ec62b0a063ff282dc3152079416640988810cad415e1f8818ea0ab00940108dd8a0a718e428d841ca0a305fc816504f90ce1e521a0c64d00ba109219fc33f070e0d02826c04b0102001a7f8c19b1fe140f60ce903ca09722642f78718a093067413181d1017e411e3e988950f4141162978424a08700340048124a0830024093503f8c16180c13d806103c140f631b805103a51e8e44187a2a077118c03f43098e4e1ca4094430586120e041824f8980d23e2281cc52d083d40de2c1812d87b21db2094c12d002604a281ac1a3006e06f2352c0d502011a8635285fb0d411f7e44287dea06718d432d503189fa1652817c3d5067140b606a8126a057204c44050298c4e3dfa0d9c19b005208bc0d9502781aa041a0f2c64f03c920461be881d10211ff644e87fca04b094c12d8219015d408e04180aea043056c0aa80ae89c31384374501f8106031280ec2ef0201406e0d382190039400e0249002a0330c440e9488b8c7a106e1fa841a8f971f2c441888aa02f0b2c1c95015870a0e441285013807a040a808c1a50c961832807c0cb0f1d40361c28594a017192c02d81e0a013098c53e47c780e61f1c45087908fdb22543f65007819621da3f4c89f0fd140167fb8840a0070fd420d8073103e227c3c75001842e0a3a7ffc49b1581212644e88489ffb116c7fdc03308193fe601e840c9fef227c40f4ff5833606ca7f9c05900ed1b7e36f85949fe30b6c30a802b03691c4e3898762816f035408140b38166002c05b47358baa1cd43b64fef82a60f2408881749fdb054c1e580bd02ed133633484cd0db13fae1e9871f0ed91c3e38786ff0c193fa61e985d10eda191c1d885b108ff1d943368fe088f711ec2ba847e9fcf14847f2c7850f793f8e2dd87649fc31d8c3b286dd0c4a1832082c105001a04227efc1a3006218b417b81c280ff01fc004807c9fbb00f4204477f800e1dfc3be4fdb8cde11c27c6c0671f193f6638f876d0b121ba23d4c89d0f513e3629d8f8c9faf18842034fd58c4619aa7e9c61503653f460d2832903c53f3e0b481008a1313ec28485949f9b069432281e09f970ebc0c84fc98e3a17bc32d4fc7832e16cc0c74fc58b6a125a7e1c2cb06753f0601e81069f7f00f47dec50d020d3eee0aa85949f7303540954805910620127dbc1a3007e00727dac4df0b293ece3138491080d3ec62228fa29f5f189c248840e9f5b14d42ca4fab8882108a7d4c62f007e102a7d3c8a10f8d3e960bd80c88897112c7d1c64308453e86297844908493e7e06b8392811b056c046427984f209cc1c94f9d9106216a7cdc017025d3e3e1e783f28f733e3c3dc4f9989463e5e3c387be9f2b19442114f93834a07927c8c0d502493e3e456886881ef03f407b801c9f1b19342134f8b834a19440f2479b912a1e6a41cc8ad107122be44a88ae9f1319440f14f8790d2213e456884e907b1ebc43547878f0e20f23eec8a70fb91e163c2885290af215c43888009f0b1fd444e87b09f07055c0ad80c49f030a7453c4f7f8cda1a727bec7850ffa0c6a454c78911513dee0d381a907253de610b82569ed33da45634f6587823d927bbc8170f5f229c3d747f3914e1fca7bac8d1003906e626d8520815302a40dc82589ee719247b8c06708453dbe1658f6d842e0ecc1c94f6b82a216ac0b04f698546298a7b3cac1017a28c23c6c78d109e14825e4c3c307822f227b2c2c50635206e315840c8197227c3e740c981920044065478b8f16206a3f2c8850fc93d8e26f850e914b229c4524f61902a3d7e45687b88f8321c43e04f5d8766094a3c4c7890f69) (ReplayFast.packedGroup 6 0x1f421e820b07ea18d4024841d104e207c433889f10fe1e3c87d90871d812e1603e8d690dea10f41058b85111e440409c8e6321523a6431b90810fb2204c440813f1c6a03547dfc65b0c263b0417c8fbea153069487f5081a206441a5c4d0811ad12e1603e8d690dea15243298eb508ca223c03e820b087a2e1c28a8ec30a2e398c1968549025215442a78b8921522e12885c5ad0bd5413628b841c911f35a484086f59ad201f41058ebb209a1bd43a0874722023b0c76086c10c66184c36d865710ee227c3e7888f2206192422184250a2214bc38e8e6322130c2c18a90d91d311bd68268ebb1ad23aac37a8eab209a35a409b8e6300ce441e3248426a20b019c210510380fa01a40318e9921c6385a880c0472202069474c48538b02214c44e8860a203011c0228e991cc643fe1948f88a1c718dc8474087810e1652826cebb1ad201f41058eb5086a43fc3a38ec121f621fc4338795209a01241fa87411d8601f421a820b0e8e3b0487d8877113e207c8298e630c6a1074288887f10ce1e543e780d50a0a00f4083835f21c604ac74c805f211e385a87fcd691d5604f475d8d691d6a3aac09b8e63009201f421a8635041638d4282907f20aa01cc3cb8813110243f6360865ca13f427c423502ba05638d287dc613206543e6032832921ef192c0f150b78c9e42da87ad07f21e7415403950e380fa18cc1fa84350092107482985111cc6019409580d5209b38d4024807d086a082c815c02300e53dc643f88670f2a01ca75ec797205619622f9d02b0f2d01f603e85f308523af43218f7121c63af43a48ebb00fa17cc21481351c6a41346b4805d21ad4136871904d1d7914ce29b85328fdf1e5415388670fdd41160339044a1e313e42ca4f719ee2398a877c0670a761092871c07d1d7a190c2f9842921c6017421150eb8a1a1032871ceab1ad201f4871806720d1438e03e85f308523e8c75e50dd80d2108a03ec5f308523af475a807d0082438c6b4805900b6015c7318e991c2e067431e90dd1d561d2439f87451d763b0c7608517062a1b6c38e8621112e220c3ea81d504c63a9431f86cf0cd5437675e863f21c635a486e90eb1d75437603e90e31ad2016c74c80591cc60c3c75a863d033a01042f984291d7a1cf43a18ec31d82146c36d871d112e220c3ea90dd03aa07bc12e8ea50d9e43b686a866aa1c73ad42f98ebd08663aec3a4909121c543ae03e80590276398a874c3e1031d42ee214807e80fb3ad42f984291d7a42ec3a4807c8f3b227c3ce50e7819a097415350c3a18638d285dceb5217617cc214807d9d7610cc03e47e9833a1fa2872c5db07c2065a85dc5f3085242ec03ec07d1ad142ee7558ebd212242ea871d0bb1d5543860bd8126a197002c84c50bb827a38d2403c8ad100e0df284bce6311333aac30bc1371ad117ce75e85f31132019c02e8e631ad2185c826c7492179185e02e8d6900ce185a44cc5f300823af475a904d1132016402d8e631d3218f43a4873f0e8a3aec7618ec10a2e41f436d83152175226675e85f3209a3ad46b490971d3218f43a4873f0e8a3aec7618ec12196145436d8898a11f06740f8908ea14b01cc31e83f50f2e1e54409886710521f5c20e81172141425e6b480651cc642f43a4904da12e3aac02c8e632076413284bceab1d6a35a48528eab0c2e019474c81f5212d437e30e866d0d8e1a7a86ec30f2141436e09a8e6288a3190c2288422a1b306947c450c58e3a43143ec50d7805e01da869c03300f5413609d8eba8be717cc6b48ebd08ba01fa3d0c13521a51e7e41188950f4202fa3bec63d00aa06741fa808104c641343c187810efa204c43388a110521f5c3cf841d03aa047c05f50d58bf61ac2869ce3521a300bc03a50cf805a01d23f4c1d105561fa43e750c9805a01da7cdcf9b0185431e18781d2892700e424950bf8be217bc2f6851b20a60c4c85dc827217e1c72858c531065a04a2857c2f305de0e4a854c5ad02fe17aa80cc19d20314116321844d208942660bd80c49f9b09ec7e650938c0a0072845c3f5062a414c8509065a0ca209a379c61d00721114249c4950815121e24984870b2914ce29985948c2f41a475545f39d7a1bcc2f685ef0c1e17cc8638ec30c2e3afc85d8eab0e9242bc75d8e99008e424c321908aa12707c475286d5008e19ac222908ba1923ad22f9c5f30bde17b48638ec321263a6402390991d561d2475d908b0c8642a43cb8813088a226c21285110e314266023831103a61f3c44f878f216201ca849d093215e3aaa849c64521263ad484c90a4a15b12142ca5093a14a012432281a5218e3b0c2f785ed212601cc8568796a1071c7c30646178c2e3b043a187452105432e024907ca10f01cc0a18139027e007c82a8eab1cc638d40b382f90d491bce75e90870de6187485d8eab215e3a640f88ea50daa432c75a8643219b111433550cba18e42ec75590af1d323b0c31d80470e8a3b0436d87491d76432683e85151133209c43388990e31431e39e873f21054316409889aa18704c473150bf90ce2262379cfb10de5222644f888e8deb14bc83446f39d7e3ad402490bf1d76050c755873f0e8a42bc7618ec11d3218e483e85150db61d6441088271142219c44488990de61bd438e84e909d60b5c18a8e351cc6430601e9026a17f1d2485d8eaa8107020c06350af8c8a)) (q (ReplayFast.packedGroup 6 0x3aec218863507ea000428b81350276107471a8eab104e00bc433807510fe004c14086550c263b04286906685033afc75d81351c6a151403e8eb50c6a0fd42188517083a209c43387d702763aac1f88795033a32cc35982bf04ba0754185836505de0a0440f454580fa3ad475f8ebb08621e5431a8ea51eee3afc75d879500fa3a940f98ec31cc63ad4218819d0c6a0fd42a24f77913e21dc44c4ec380fa3ad475f8ebb08621e5409d87cf21163aac3098ec30e763b02249c6270925207e15f8f6d05811f3e0ce863507ea40cc43b889f0f9e207c83581d29edf016403a4ebf8002376622d807e9ad30f547b74b8980fe00025c3c45b00ed1e560008e9900b61e5421490d28f6b1ed41be8871101d1e5674c8795000238d45c2c02f108f016c03a479580023a6402d81a500fa3ad431a8b870f2a209c433887f170a3aec42390f6970b3a6403e8b890caa0694000807d0d823a9413e900a8f2b00045c28ec300b601f475a863507ea107482985111cc60ca43ca4b89800201f4309905d1d812e1e75581411d7604cc731885b00012e1602d85388fb3204c3ec41e583ee079244dc03300e922660f990fc911f015c03a88818016031a43ed0070cb1216e019845b1fe5141e02c85068a8b1f3c40f81d303a2107418582630a221512423c32921b51e5600085078256003403a41098c8e19b43064087a00e196a037c77f1041000603e8d69010e083475580010092440475a400180fa35a404381f91d320834755806f2152398c85e8d6900fa021c1068eab00023a9465981f91d3201bc034865103c642a473181311c6a05a417981050ac215ac212406f80fa35a404381f91d3206941068eab21f235a473190bd00fa35a404381f91d32211c0308e170012004c73187951c6a3ad421a863507ea083475580011d4a32cc2838ec10c2601bc1f887411d86414c41088271142219c3cc887f0a0a1954083810302121acc177815d02ce09e415c8dd90442020404c432b834a0cac32781de908f398c6b490bd00fa35a404381f91d3232cc0008ea5041a3aac3ca8e350a0a00f4084864b03c706940f181e1064609e2084c2f302d204223cac1311ad114e60d290b6810f35a403e8087087a3aec21a8eb50852000475285390a0a00f420685ff0bf218ac760841f0a2214b42978ec31cc618cc88486db0e3a225c44187d5207a3a6403490788a7335a403e8087087a3aec21a8eb5085214e437ac52f220914ee32484248a73430c6b4423f8c9a40e20eec86b02fb229c42340879ad2220474c804700fa220474c8637047e14ec0be8511010e3aec0008ea51ad2226471a86f51cc614d429c81dd10fa21fc441886710b61e541f890f320fe059c27481990bb61572440c23f0a76021c75d90851ad108fe0be8511010e3aec6b4807d0ca63ad423283f50c6a012420e882710ce21fc87d813f1d8238d4819860f007a43aa0eec03d00fa32cc32d90630c1e184c75f8ec10a1a103c7d790ac82fb35a403e853b111e05f4761863303ba035411f806721523ee474c830b033a011c0e987d9102622047df423f80fa05f476180871d76194c75a84650a2a2e1a0eecd69010e41c475d417d911e14ec0008ea51ad232cc19688991c6a03547dc812900220024020806700ca05f475a8e9903ba43cc0b3901d047e02b244cc0871d7604fc6b4488f8dea398a3cbcf7707c91bd60438ebb027235a230bc3f5209914ee0438b891d750fae36f859501ba139a1ebc50b2061021e0008ea51ad201f4659808707ae1444295852d0a5e3b0c7318045026e3aac88490871d32069403486511f120784191832504f604c413c81851c6a0fac0b4818e89f318cc7e443d7810e35a41eb910107ae021c6b4807d0dea398c29d86171d8618cc815806700fa3ee418583291d32067427c81d28a77021c37a8e6300ce01f43cb87950a76204c4338e9911021f5c0ce863703a60c2c095800d0cb6110c307861320e63b0237ac3d700fa14ec74c86370c2e3b0c82d84f98fb2204c440865b0c2613e230bc74107ad14ee29d808687af021c84b8649010e019c1eb45ef833a074a29dc0690a6319441ebc443084907960ce8637218d021e75a83d71cc6021c6b4804921e601cc01181e51c69021e75a808700fa1e5c40988810a610f5e1eb8ec31d6a021c6b4804907ea01f4829882710ce21fc298d0fb09f31d1c76043d79d6a1d04043c0871d323aac6b4804907ae1e540ee88671d861f5c80c43d79d56185c7318d69027a38d402490f303cb141483f41dd833a01f431a87970f2a204c43388810fae074412e90630cba3afc35986472169021e7558d69009201f431a83f5010e144420e8827103e219c44f887f0f1e077476190fb20663b0485f8e630a0604f487a8e3483bb35a40438eab0a6241a2043ceab1ad201240008ea519662264731806503ca3b0c0ee88130f2e04f471a80d5205a414409583d7065e43cc01a823f02ce41fc056850109f2021a0eec1a500fa18d4440889b04fa40cc0ee85ef06161c6a0f2c27d00ca069419b81e4800335a403e820b0dea10f45c2851121023ad44479101210a3a6431b81391cc6019c29d8ec3209604fc71a908706163e440b6817b1c2e41240008072a10f18dc0ce81d30fb2204c7e4c88111363f22825c07d0c6e082c3cb87951026219c440904b0cb542168549084a103) (ReplayFast.packedGroup 6 0x1b0432b507f8096116c82850799092217a835c62d0385414602d90d2a073160c2a04ff18bf2108a6b4c3b31ef1226e31181c08fd33e9c43c8658898f126c263404b80663dbc025479f809a098c31b87e8849b09340de404b8f3e3cf402e804b20d520962458f4a8f3f1e7c7aa84110a8601fc41284571e9520967498517111638923cfc04b1c0200b4441477d8a2e10ac20e404b9d263d540258e250efa015c44d477d8efa111c79e477d9eaa3a4c0258e250822145c2a18a5308ba3d6402b80031e2a07cc44b8ef480973a4c7aa808100fe10a43be816d104a434402580031e2a017402d8f3d1dea145c31e82630f3e1072412c8251d252e163228623213607840e18d6903811df603f842900063c547498f55088e3cf42a18517027628e47918135021a397c7f8877d170a3bd27f8c02f00523b2c17a8f9d8c5e070a755c10d000d226e03b802f104b04d472f40038006414477a445f88be01fa410cef500b6433a2aec62f0381000e2ae8f590006016483c47a3848a0702001ce930006397c6ec81351ea915766ec8f550006397c2ae81ed1d9600c47b781351d25157685d889b1c4a01340018e5f0aba3b2c01887a31e4618bc0e082451c0202040138f6f1d26033c7f847a3913638940018e5f217637642ae8ecb0ca61e8a2aec637009a00ac30a855d1d76218c79182210cb621dc06581d104ba0fc415b455d8c6e3e9c43c865a83cb434c0f280591d25075679e805d1f45000e03f800308b63d52001c02f00063dbc7494003805e000c7558f3c800700bc4238ef50c7a420403f84290c2e20a43ec88251f3a01d400983f10a92042c20885430a2e226c712804b000615742f781d504ba0afc3678f5903da3b2c3d1cfdf0e9515762ed807f085200bc2ae84e90222040c090c1891471000e01788471dea18f4840807f0852185c413887f10521f6441287a310421e641f88517113638940cb819902da41fc0ae81670d663804001830b06ca19a417c8f5920723d6a001c081009604840ea800304ba0adc1108098a10304ec791507f8216226c09d8f2307e20afc1ed8fc89137015c44d50798066117403c50738506031a838c283010541ae8678e00a0d318dc0fc81d0912f0a2c44b45018a0243c2833c2d70209185e0298616a0cb1be430650638d8a1312829c2d309c11c7628c871ca0a3016c44d50058a1a103a042c085043d222e24d8ad88987222c80284c2a09b0f641c9504b8bb60642824c24b0d960aea823c5b10ebd40e6309865497db145c56c489f809a227a5aac16702092d1e5a38b5502222fb25a3c11702262d1a818c5ef20ca1072816c505081940ae35f8658a03b098c0e8500b8c42102a75bc6370c7a3ada060c2630181401e02d8078913b16242f5465f913a3abc74b81f31d41197632f85ed0cb901be037841a9fe3067418781e503ee021c3e885f10efd3fb6067802701021dfa7e9c613010d3f46286881a9f9b01742104fc98bb206127dfc5d10bd50236237808c9f7332bc2ca4fa18bde3e2e3c087d69ecb1b1c33548ad809a098c31b81d0898f18d4361841b200a131a453c7d5100a0d6e1f1835a9143126c13180810c7a030244fcf770c7a098c44f40c18182411c0e8489f90521f640e8489d913a3aa40f78e9c913b07dc1048e94913309f444bc64b03c122561858128910b18dc44c488380ae01d243ac43121f521c602190e290df011c847486780aa422a432c3f520a5218e0cd8fd282c305440b0417182a605c20bbc15302ed1d763aa875c8363066c0d841b7833606da0d7c19b035d06d60cd81b482c705440b1416582a205920afc15102bd20761a38f6482f3054c0bc417582a605d20b9c15302e507560ce81d4839b06740e6441d87ea10720e8c19d03a1073e0ce81ce88330fd420c4803903a200a3e1c81d0f851ede40e87b6909721c4437483590e2212a409c87110691eae43887aa8f07204c3c1478190ce1e02413c867104d20ce44288329057221441547f5913a1fd2406c8a710191dee453877a905f229c417480f915a203a3fcc8ad0ff12186441889690872254421479991421e62003c89f000d17de43a85f68b0321942c0485f90c2160242ec8630b01203e42e8580901b217c2c0437d901e0df2405c80b06f92026406837c8ef720241be40078ef6001a3c0c781000d1e0e3c180069f13181c34e4f778c7a015424d841a9d87192420f4ec180aa42820d9c6190365222e02a888a9d7f17347f64ebb84063fc275ac0651fa13a660338fa0843f069c10f41e1834a07820efc1a503bd05ae0aa816a8387068c0e141bf834606fa0e0c1a303810b560d482d4837b068c0de418582ae0612731c64d21dd385e032909c8f4301847e6473587b21cd212dc0691f15074e245840a80fb0e341c4833a8003074c75a807d00021e8402c804f04b532ce26f853c97130b5c352425b9c2e432c03a41d38002111c5c440878c6e067404381d284ab09541c1825a8f430004659805b0f423aec7318e9900f9398e00087a11d7632cc02d8e6300a63ad474cc651089e108a3d0c0011966016c3d08e629c6b111c2114cb39cc63a646598ebb026a38d4028807d000200bc755c05d00e93a96326842299670004028807d0f2b113c03f454580ba0d06324842285df113c2968340850319b434d407d800201f47318059113501f603e8eb51d7e))) (q (q (ReplayFast.packedGroup 6 0xf5c366841f0b9e135a24fc037038102ee72f80031b7a02ec85041af85b606ba05dc0031b7a397c840854911423d640258ef50c6e000c6de81f9068a008c0ce8e25008640b4039878f209e032c43f90690bde099c05d8f3d170a3d2c81580d38c1e18543098ecb1eb600fc87740d18c5e43aa05dc023008601cc3c78ff70f220fd4801841d093e02ec3bf80cf01a6034418d88570a412e160018b851b7940b60018dbd087610d47a58f3d170b192474c9034914f1b347a548a18006229c6de404b800636f40258f5911423c8c70b8e9303c6012c7ac88a11e46385c5c25007807642da5c2ce93000636f484890d09143012c8038f5883ab1b8416a404b809607540018dbd1e2a106610586c114ad0c96428851c864700e420442fb888640b2144c6c10cb90a1630a880482d318bc01f840e809738940ea8f150c96012c7ac86cd1e9605a435581e08487089c5204169a00e3c8c70b8e93000636f4021800900d23cf424d816903fa08f65c28eca82d3000c6de842f217601cc3c78ff70832145c450404b8d66000c6de864b0086082c025824302d23b2c01290f682d3000c6de81690076422a0b4c64b03c20a2484d8345000636f411e8381067a04f472f816905f61a92121c0031b7a0194856423d8c96000c6de8d1d05120a141c981371d260194197909a8097000c6de820b0d66192c0218d1d1e46012c0ef90d921360a241428f3d00260024032885b1d263b2c121839305da0b542fe81c280973c8c0018dbd04161acc32580431a3a0ca419283231d2608f412e828503ae0e4c025907f003e000c6de820b21ef216c79e8423085243d2025cf23000636f4105804304863cf4211842900963b2c01290f580e61fbe827887f0cb9012e0018dbd00960bc470081bd21e208843f74243800636f4021885b1d96012c1788e01037a0884121485b8c6a10d442d423d86523a4c19183250c96000c6de804303c2004400480691e7a10d431a823d1d96216e01282418c2a438a11ecd1d047a08841218e0100960902121c635000636f421a8021010243c480187910f1e413c24d87991fee21fc7a5809d0c2e19642398f550c1e114c205423d837a070417885fb043e0e4a0eac64b000636f468e827d03aa07840ef80110012090c3678f59041a08147918ecb064a0c8c42d8393047a41ee338821e848709f432590d504fa192c0f0800903be000c6de8d1d20f63c8c1008ecb0382070c121823d209b0b2c826507b86c20afa0eac0031b7a07547ac907b00ca3a4c8798f230e924342879ce93000604dc6de50dd8852096e310866a83ab192c71280031b7a096c0ea8429086a437479e41d5800636f402190f11c020754765802500e5075613e864b000636f468e803703c2075403290ad1e45096e13e864b000636f471280431a3a1e3c7fb825b1d9607840ef800900d23cf421a86350836126c7a586d10d620f642fd86710382070c121901684b709f4325861521e63cf412d80690e6a109a879d04f10fe000c6de8435206543c6010804300e514c62978530a0d700ec17e906aa1df0bdc0e150eb807e10327b8c04500423dc2871cebd00e514ae29585290b29436e2408594a1a304e47aa5087800636f40989086a197050c791424184820e4a863c16701aa430e17a810083a7188422a81d2a17f00f47e841d38072074a85ec47d106621725c3c0031b7a10e45c350bb800636f400f802500463b2c72f90b78c46427617a81c285bb0b7484e5007800636f40a19006a15b04dc74950a980ce3e8a850c13d1e45427630d81b49f4b032c7fb81d10c2e09747d28e928daf1b5c84bc4550cd5423e165833ca11704f472f5007827a401a843c17b1d254216039900f03a1420609f8f54a0ff00fc765503582623a4a803ce5f170f42447aa4b85800636f468e8623038622047498b851dea07d45c38f22970b01945c24b87800636f417a8e5f114f04fc450c7491ea922060018dbd026e04c479182f51cbd216e12182f103792086222840a8ca319440f0435b847a0e4a13cc5db033109360888aa283c704c472f41d5809609140e090350bf217ec17681e304f200440ef821f064a0e4a025c2f10499000e025807f03aa0d6c0018f1508c63d640f9882086b7012c0ea835b1e7a017422790c886b70754016804b06b618d431e8f591dea118c803435b80960d6c81d8f5886b7012c0018f15210a216c02d80571dea389445680cb10ee117c1ad485b83aa00b403b845b00951e56440807688bf1b0c216865883ab012c0ea835b88be3d2a0eace01009607541ad8033170d0d6e0018f150082017402d80571e7a3bd44508e2483ab000c78a804b03aa3c8c019845b00f6016c77a81f30e923d620f2c03103810756025907f1dea07947ac846306b618f40ea435b8f2a0d6a402c029044e3fd23cac04b0c1e1e54765861b21011e560f28f5900063c5483f8ef503de012c018908b03863a4c16b830f114e1e521adc1e51eb2000c78a907f1dea07bc42d8e93061e1e543e887d51f4e20148438ecb0062188c0e182d706b5421e0f28f5900063c5483f8ef503de012c82e90911eb6397c16f9086a117118c0188ff290b7216c0255087805606d23cac051061e17ba0f2c04b03ca1e5479e50858096184c840d05d1eb5079683f8ef50c6e000c78a81ef0096015482e845b1eb6184c0f280cb10ee) (ReplayFast.packedGroup 6 0x1ca43b650318ef61fec18b502d8f821f9a815c1c704d13f4e1bb82e49fa3084414b82369f7b0ef43b24fa586ee088c1724f9b88d211f27c8c7070ec53d6e31290b89eb31e042fb46818d161a043064f1587763c522c5c58b092d3d56313840c90af215c18d458f8b1e125a7a5c3bb0b621d8a79ec46908ed3c8e3fe87bc9e2b16c46054ef58c56102a765c64b03bd3a4e3238fe09cbf07ac76a4e258f6e21320bcc5cd017a05e2700c4df0a7d36f60e383189a3f0e1c1814d1b88d2129a3ffc7e50ffd302e3478764970f3e5c2534b858c9a107a453c0eb02c12286183838d04a508e616c8238912f1fd4173416590120592412c63f0cd51e9e3d38144901320cc3d947e388e216523d3c7af0f4d079631181e48f8f07ec40244c38c424332193c63d03a108f63e3880481af035c16a41e3a0f60e4a0bdc05f1f35034e30a80250f221e3c7d380cb10c606d4834839f0422020a05dc0250f8e0a12041c637008e41a440485ee800708f405d80b9000636f468d8d1f05fa3bd402380d31d9600940bd81e300c601cc3c8878f1f4e032c2618327010638043f18f590c6e185443190690bde06d4116822510130b141e3826f0fca20223f1c0bb03c613f62228182864f05ec0018dbd01760bf477a8047047a034c765802500e61e447d381e3030613f47008285064d13f626180bb03c6018c04144c382f6000c6de80bb05fa3bd4023823d01a63b2c01280730f1e032c0f1818304ba41a4193c4451eb1078e1938f3d0986078c05d82fd1dea18f40bd80031b7a034c7658025008e08f405c8d1b1a3e01cc3c8878f1f4e032c7fa81b51d8207441cf82c5078e08443bd87e304de0a5c42d84591eb10c9e7aa8f3d01760bf477a863d02f6000c6de80d3064e3b2a261c1e301a63b2c30a8f5908b23d5405d82fd1dea18f40bd80031b7a0c9e0128047047a01cc7d2878e851b17443b641e382f608f4525417b8176000c6de842903063cf421a817b1eb1060e031834082f718fc0018dbd085e229c86e40d3800636f426180d308520d0479e8435085e3d647a5863f0c4613f2069c4c301a63cf41a0844302f6397c0018dbd00763d5431781c305ea432a0bdc4c301a63cf43248427000636f409f8f550a5e40d2069c4c30176347444b8f590c4605ec14680d31d26078c17682f1007e070480d839303060c9c09241e3912e3d64311882481a7000c6de80d303c50a360bd80031b7a034c72f88971eb2188c31f80bb0986068c68e800d03860bb417b82f1206a005c06e86e90c1a19c41c9828d030603320bdc0031b7a034c8508e5e81a7225c7ac84c301760bf477a803b216e034c06a863d000636f4023823d017605ec8708f910a220c2c81848978986000c6de80bb05fa3bd4023823d112e3c8c069813d1cbe41ac0bd8f911eb60c2c7e948978176220417a8e5f210e18bc05d84c3007e0704064901f050635a2440c62f104b00fc0e144c3800636f405d82fd1dea011c11e800900c6017c79e8e9309863d6421a88810386183c3e74823894e17ce3c3885c898702ec02f8e930012188c44081c2847b02ec0018dbd05fa3bd40f5823d1d950bf60308896847b02ec0018dbd03ea07e40f88f231eb23c5431182830d9e08f40e18363057d08f605d800b001241ca069d0f31e4502ee05d804b1dea000c6de8e250086346c68f803d047a380417e80d31eaa42442828f5909863b2c012826700e610a421d88251fb9099e30a80250c6e010c3c8878f1f4e032c43181b510e241a42f782c5073e099413388070fb608da261c04b1dea02ec01e82fd01a63d548488f590a0a08f47008e250c5e05a417d840d08e6122c79e84291e963ddc24d882310861afc26242fd8176012c77a80031b7a07ac0fa81f91d963c8c85b8f5881a708f470080bb05fa3d640e98f4b170e034a17ec0031b7a10f4069c0d3047a380405d803d000636f4712804300e604e40a180251d263c8c8638eca81a7012c77a80031b7a3894021878f209e032c43f85f31eb218dc21e84c30bde034c17e8f228be71e3c7fb823d1c0202ec0258ef51c4a000c6de81d31e962e1c7bb8f3d088a3e8c03381391d25130e827887f00963bd40018dbd0c6e10f432d423d817600f40258ef51c4a000c6de823d1eb207e431b84c31fa23d6c30988a11eaa10f487885f30cb5228611e8f59017600f42618fd11eb6184c0258ef50c6e000c6de81f91c4a020401080430a0a103420485f90bf618bc2398ecb11421e443e8807303a221bc21d825d1e2a3d2c36886b09143000c6de80210f323e9c04d81b502ba419a261c04b1dea000c6de823d1eb218dc71281f9085243c43c780cb008617bc827887f05fa130c791450b8c06422217ec04b1dea18dc0018dbd03f202ec01e830f1d26196c06a86150c263b2c7ad82fd1f79130e0258ef5000636f4712823d1eb218dc0fc90f1209e21fc069865a847b38940018dbd004202ec01e804b1dea42447aa88a11e7a18f421984c308aa3d2c24d900303d608f2261c0bb0c4218fc047803d081a102c28584c3092e13f6366866a8987188405d803d081611cc20684fd21223d540018dbd11423cf42198e2500963bd42c584810a7a3d2c24d84c30aa2302a450c6210176424431f803d088a103427e88a10b163e8c20f80670a81228605d8621007a1114206850b104218fc0478d1d092e)) (q (ReplayFast.packedGroup 6 0x31e41c28587071e1d0c3b38cdf060e0b843ac8ba898af04c46494bbd806630b401e8c79027e33620d7c13d19a1014e4b58053035d2ec67c18c6c8c332014682444988920d021f1c13d19d506be00f803f006600f487e8cb9187232240fe81af027e34340988ca307c6344c43187c5019605640ab813d2086049c675830b0a5e0ca467d8ec119950f8e00f8131194605540ab904519f60124039842f027a34148218ceb0bd20d840c941af98aa07f40d742ad827e34320d7c7911f4e3fd414281af0c36344c67587451a31014e4b5803300a506de36684d280a7014c4b582ad07c6007c61a8bbd068230c462b91190c3200f461281b71f4e21e45d88c370d6e07fc31a84310cb12ec623985870b223f5c5d8850e98af0ab44b583e30456007c88c803d184a06dc3e4879b178e3e0c6114bc7810202725dec96b055a0f8c0298bbd0852446430c8455088230dc61886b703fe18d43f481b2977b30d411583850722095c2c9858d0b0e125c61984750bd617745de4053870a0e4412b896b055a0f8c11585930b0e00cc0298497223630ca029c96b055a00cc1f1822b003e44640cd803d184a06dc229834118620fd40298f83184602045e3405382b6013c0298c232132309a3e3c1fb03fe30bc3a48c36836f186411581b3036e1f1c0ff82e1185e30dc3a28c3a978f3af4612480582aa055c35ec5e903210f8e0198c20855b0f8c5e38c4d0c92443c7d583e3189e1af44b5801f02aa055c87e8c450c3207f440287c90fda43a41564bc787c625ac00f83850722095c2c38f9318a618fc67e8d0f085e10cc6278c51007e1b3487e87430ece2f1c62b4d0f803e012403987911f4e443c6228619100933f662983850722095c0f881fd040e311c6228c4b2136188c1af81be900b43f47fa8c4487c725ac00f83e3100a33f46878f93212f3e0c6354f9380921adc308820b086a18d48714d0f80920fd4115801f0102343c01f803d196e321c0cd81fd03663af63e287c9000e1e6c07180989a1f1adc308820b086a18d475e90f099fb322c1158cf70d6e082c67e87d10fd60a9c12e803d18fa425c63288ad198204c409e864b1f26325c1948ce299fb164c0ac858d0b0e16440ad8fa703663edc7dc4c8b8c923eaa402c3e3045625ac1c2839104ae164c2c38497225211d4681803f0d6e082c000819b050a1f143e487ed054e097484b8c67008633f227ec4290876060c67b43e3845625ac00f83850722095c2c981550b0e0e3c88f81ab033618640fe88050f8a2ec41f1849709fa0fd4024823d085e341c01e830718fe0b845828ba30126038c00344fd8b26161c24b81fd0c3220143e4879b0f8a066c115801f070a0e4412b84fd0852322c67ec01f02aa299450588bf08ea024c01e800701c631fa645c0050086027423a912489fb07f430c88050f9a413c3e4879b045608f48788005013a11d463384fd19e10f8e88f81fd0c3220143e6904f12d6007c0ad815708960f8c11e90f10092011c632912119810f8e3668587070a2ec43b3822b0722095c1f1843319162f1c6874c8b99fa00f46458749027a33b267ec6cd0b0e0e143b38bc78d761d645e343e3870a08ac1c88257071633f43a483f307c6338a67eccfd03560e142c3838f0b2233cc01e830718fa143c17084eb174d44a611583850722095c2c98587092e2992893d12719e210e46795127885e10cc680512598ce060c6784bb18b1a0e2c39b876c87c71aec1f18bb0a23f447c115806d070a0e4412b85930b0e443c88386bb16e61b3424b800108ea2dba88fc22b070a0e4412b911f040e2902891c15b02ae448614580cca23f05640ad8fb7195a447670b8c8d0e9204e465a511b88ea299288cc03f006630a288bc329208544560ac8157027a04c46568c8d22270ca40924c75807a31d287fcc29220e082c0f08645196d43f687f90fd18a943fe113822b1971425e0ad8157019925ae1c2839104ae164c0ac858702b643fc66e8c49221e32ac117896b092e00740d28cbd0c0a17fc4a381ed19b61b3484b496b995608bc0ac815b12d611d466b801d034a17fc65e840b08ae30b40f58946a21f05640ad8fb6a21b05640ad910ea1ff43fc0ac815b221a08a4115910f188944468078072a21f068c00e496b82b2056c4b5801ca21b0e141c8825702b2056c45e801ca213440c22e9107a20e079c0fe8c2aa20f32a40f88c28a207440c0ff81f31951440e65b81e7199144067c1828ea1ff0e141c8825721fe05640ad8c55199600740d18cb9044e079c4a350ff82b2056c0d2801ca1fb08a462250f99f0630fa0b9c11302e51c4e2db83b70e2543de04b81628cff19fc344860ca1b312c42cd809702c6202486c50f3877a16fc86587650df21c42875c7fd103143863378594a1bb167c45350d98b363e6a388c6870cfa1832380c7010e22183242ac78710a908ee31590bf081a029e053816a846b08ec1b58234a1a31b2485c50cd8b721c14865c3bd0ec5431e26d854f09e13ef62df8fbca1430e6414a90a0a17735bc76481f91d3d181e303871485d30ddc174457f8afe13ba85bc3dd215b1c9c2ea876ca143084411b508b89b6203a844c5b10ec9421e56382b314f1193e32781dea1031bc4173507f87621d92835c097046d0b963fa82e4a0cf18a40e0502d8dc6139a06bc6e501ad1f6e40387db046509be816826ea06b) (ReplayFast.packedGroup 6 0x7c410384c5198232bc6718e17200e325c0988c7c898b00bc150820703e2089c14281cf048614c4002815902b622c426288411fee106c3188fb719522da465648b1805e07c4113815902b6126c7db8ca921fe0a2c62f453182b2056c6298531044e22c2298cc53186e340c67b815902b614c4458cfb7196d14c62988049085e00840fe80730f221e645e390968a630124217802102b2056c0ab8fb7196e07f41138073047a1e4c2f687ed2006126c25990e718d5090e0e782431f6230dc0ad8159034a007401e8c870262328429888b0977b04c46504ba98df21ba25b4c1a512a525ae0aa81570325254e30e838f0b2219b430687450e7e1ba2496cc7f027a3392485c6f90ec5090e7d881cf005e0e440ac838502b6314c61b8cc903e23edc1288243196d22c609f8d0a90b7081c67447c98f921f3c530829715751f3e14a829d14dd1f2652d8a85054629da3cdc1fd040e32b2380c35f06051b4e1c285870da51bfe012802118890a16002828505f913e6380876288331b2485a4285870a0e448878250839f00141c88159070a056c0e78fb704a20bf20e7c0050cda073c214802f072205641c2838f0b22056c3138fb704a210646108c291866089c01481ff050a10b421b87c9186230d43cd8649030614ec611852d178e22f4239860d080e1a8c37f86e888330e141c8815b02b2073c7db8251085200bc0ab843d041610ec21a8d01189e41540008cf10336089c14281830a761f14633852f117e289c04080431d563262196c2e116d10ca604b8a5a85fb189c27c41cf865a00bc20c802f065a082c0e786b311620ca401087cf221e0bf431a87d92006000424d87ef9f06317a17ec20b0b2616342c385911f7202ec023804319820bf463247cf865a00bc0e7832902b2056c3f787cf041602ec0238043198e448c63447ef805e073c19683290d66082c3f7802121e201cc023804512a632448918c5c86531acc1058c5110b624b46228615004a242c827887f0cb218cc22183290a5a14ea485c073008a242a496c20b10b605640ad81a3003a00ec62081311217254c621485b82b2056c7db885a91631b24002485b988a31343ecc04910b51f3e7db8cb48f9b07fc142432d984200bc0ac815b065919761ff801c839f00bc0ac815b039e3084196cfb7185207fc1428fa710f2056c0ac8fb7185207fc30a865d20661b0c6188c8b1865073e017820b000a0e440ac838502aa056c7db8251039e311430a8025065a21e47d381b505ae04e409f8c431882196e01e86a4865b056c0ac8fb7188a185432e90330d8631346458c4e839f082c19682851f4e073a196c15b02b23edc313820b065a413c43f865d0d86000427cc48921a10cb6010815902ae01cc0a18139008e32b4646911319510ca61058c59197602ec0238043199e448c63842898c96191c66741cf90f20a220d7c66d202100be0178087870a05541c5815707e6063a041c1ed195500be04181af19b600140ac8157005e049c092830b06520cb465e81cf0f9a196c5d48087008e25aa0e7cce10c6e14440ac815b02ae2ef400e81a3195618540f6808709f201343ec8c63211a073a017c15902b600bc3e7801d034a32f23e7cc9300a206bc66d8637000a020c0178bbd18920e440ac838502b63edc00e8251195600a430a81ed116204e461684470f9e3352458c051033a05540ab88b1121625a44968091021a04447d04bbd885210dc66b8627045900be01780828f9b10f44b5465b83da07e46558031185900be649865b005e04d463c465b992604e46164083835e336c041865b0f9a25ae0198c2c8f9b081410681f91956334465e803b18f2055c88b8c568cb706bc66d80830f9a33640028391070a161c32d8429006630b421d843519ae335401f803d0912094463c84070a0633f430087630d45254e0ac81570a5e049a32dc083006606bc66d80831752007c66c8c2d12a601cc4b5865b19a12ea630a803f1955196e32d874119c1196e827887f0c66196a4b5c7911f4e00fc01e8cab1d7631e24a9c049008e011466a8cbd0a62324a3e6c62700091126106820519a24274655408399b2020c4028cd8884b189c229822d8912102a041c1af19b630746248159029e056c66b801d034606942ff8cab197a00a430a863703da1124212865910f221dc43f8fa70196413c7fa81b5045a08943e68ffd185a43c404147cd8a0a140c63c82e119bd10962ff8475085210b42068cd50ac21092224c1af19b61afc66b41af82b2056c0d7844900391b4e3a187628893112466c81af000a18740d18cab070a0e3c848845918f210342818cdf060e0b8446244518e0a1d8a224c6d3185a11242288cd4889306bc23a80050c3a1f34214842b08911f362a486d3185a068c65581a5197a06bc002861d0f9a07a466885870b2211743a2840d21ae143a3e6c45d12a51b4e0d18cab034a32f40f588ba88eb05640ad90928893335c369866a835f00cc01e8c2d18f22ef43a481ae80a7055c093400592d6014c01f8033195630b45de8005040a080466d874919a100161c2839104ae25ac0298cdd18922ef401f8cab045e00cc616801f03661f243e6879b209e2ea466d844919ae11d421d809d000a01ca224c453089133f674c8c568893336c6168cfd086a112466a4cfd995608bc5b64ba9807e312401e83850722095c6558cdd045e)))) (q (q (q (ReplayFast.packedGroup 6 0x308c067805f184e0184615838b071e30bc19c830f148d09360f78c2f019f005431f89528137187431f8f6480df00bc0138c23184201bc12e809a80df308c6168c3700c230ac0f9804100c630c431e81d10fa61fb40378c3900120934060c6c1054d026e0ab80c8804f3084616802f00120e441c580b9004e30c40348c2b051e098c0608c3703e622b43e987ed00de30e4126809b054d0306616802f004e30c40348067071602e41c8828f1856098c1968c27184200241c280cf049a03041548250865b309c615838b071e30bc19c81ef061e2dda154c749200e30d409a8c248183226c06040cf985a00bc0138c3100d230ac131838b01720e441478c2100120e1412b8c39113608ac060d10716cd026e35980998c9242d2037c22b0d6e0a9a013cc2d0132030461a8c2107220e140ab802704a230a411387c7165a02f45b840278136026412e8ecb005e019461380c1186a0fd4610808100820cb461b8635110a30940678027055230cc24d842d11b601ba154c0c1055230d2196c02f00ca00241c883851136210412b42a9984230b4017800907220e140aa838f084a114c836907504ae30e46128c3b0456157461483070f8e0cb204cc0c1186a201404c424d844213e204cc02f013602640eb8065184e055c619849b049a28d204cc419018230d42f4815702aa064c1f0802f0136019461383f518420204616804107220e143258885184a222c36482a904ae30e43f5822b12be0262445cc21185a0e441c28157216a095c61c822b166204440998b9706c230ba442c15520d90aa635986c9055208ac61c409b818230d405c8c2d07220e2c615828f04c6221204cc799004e1dfc071809901360884115822708e630e4614862921a122160aa8157032217a420ccc3303b7126c53e40c18a921044017858d0b2203046158065184e14fc28b81db111630ca0edc02f018230ac0328c270a2e15242c68591082214fc6108c2d07220e140ab81db04ba106412b8c3904562ce405e8bc08833192c20c48418cda192c1c5838f0c3a2da480887230679076e01780c11856019461385490b1a1644208853f1082076c28b8c21185a0e441c28257187208ac53541db83b60bf227cc22720ce30a20edc3910d9219b401781db002a00241c2858704a218a40e1848909f21a6a420c02f00ca309c28b85490b1a1644208853f150103062a480b9185a00bc00483910716161c2c881c504c60a3c060910703e607bc61b8c2f0c46401c0e18c2505ee30ec28784eb14fd030605c802f038a0e2c1c8828f185a098c31e8c210102010480e80c10fae032c24d882710ee30cc420907d187a22c44428c369163191c3668455216a2f3435d8c38908315242088c21185a0e441c2858d0b2210c42098c370d9a18fc85a8257187208ac5cd87270a791af6621815502ae04e435e8c508fdf05640aa80230dfe430c620465d8d9a2092116c1d1008b0974064402f800a0114116802e8a073d9c53c422d8c4e00cc22b822c805f011401781a50a6100be7c1802e839f164c2c685870b2231341138fb8805f0e141c8910f04a201140178503039e197411388bd0a611b4e635826319911976654826318bd18c633690b2839f00bc281838b07220a3c0e78385221e094402286310c0a25841138e35195d18c6022853182b2056c019801c8a070e2c1c8828f221e00bc6238c3f188a079c142c2631485073e0e7802f07220e2c7c1828f050a311c61f849b20110a161c88f83070a443c12881cf008a00bc002838b07220a3c142815902b600cc00e853112d2140c4e645318b1a05542c3815708b617ac0c84503844e126c62f428582b2056c0198475003a1824855828487ff2afc50a809714c50a161c2838f085210b42158f55196e342c2818505044e3454643830705c2258a121c0312219073e7c18cc5189e0114017839102b20e141c5815b051e319c13188c1003a00c41288001044e296a022c0050cda00bc0e78285048614c4363863f0d620e441c59101000a00bc0e78285048614c40228391070a18c41ff82508c631b1c336861d0c621a721ffc63f16d2056c0ac81a5003a30cc01d892c80933f8434d4045805e0a1402281cf048614c4002839102b20e140ad8fb704a211cc86f404582b2056c02280491f6e30a2024c045070a0e440d58251184200bc1138005039e0a1412185310c3a05640ad86c70c7e437c33583ff10820072022c005005e073c14282430a6218741c88159070a056c02291271f6e094433686c70da61a72022c02f050a073c121853102b2056c0228c4d009207f432e404982b2056c024865d9f6e3112024c049000a18741c883850356009412880730f1e3fdc33686c70d3a18c46238f7721f10116022802f0fde07f41c283910356094432e48418d8a25ba32ec15902b6251c5b7865d16d91fbe0178285039e090c29880050b260e440ac83850b1a161c2c8815b221e09447dc87ef220e069488a8c7500391fbe02480210c3a01cc3c7866d0d8e3fdc3f744c58e7e1db2022c0450f1e3fdc017822704420a1400281cf048614c430e84c5221e19b436387ef8d3a18c46548f770fdd18c61c2858712164042262c22702b2056c7db8cae808b00bc1138285039e090c29884c50092011c0228cc1195e325c8868e170076338c09e8c7c898b00bc1138021050a073c121853100e6) (ReplayFast.packedGroup 6 0x11d42114025800a315401c80d318da011c65c8c1f029e30e40128043039a04341168ccb023233ac08e80730f221e3c1338fa70196344c16e90191a321cdc68e41199872046421d84391a261d246864119800a315401c81cd045a332c61c810d0232034c6368043008e32e40128c1f029e01cc133879f1a25073608c80d318da30e40238cb9004a33ec24d842f039a33ac103900303d608146658d130c8a3ad43a4844c840f18f431c8ccb1a3a09f419541cd987233ec21780d318da126c08c80471972009410090030c7a0cb46654119987204640ad800518aa00e40aa8391008e0e1412980b508e632e466e81fd01a631b40218025183e053c1c580730f221e3c3c98fa701961fb4421820719f61b14264822d19960a3c456901d04c6344c2f681cd05560a9c22281b5058a0e641e082231622201c2cf87ad02c508b60ac815b034a01a400e4207808e32e40128cdd03fa034c636804300e61e4c421815b000a315401c815507220e1412980b508e6126c831410d808e32e40f582050402332c689810d19d5034e0698cdd02ae05ee14180c881a7011c0028c5507220e141488253009705540ad80390159011e0ac815b1f6e001462a803702aa056c0238ca302f608b2023c04b19f6011c665800518aa0e441c580d318da126c1038cdd051e4022103c03702aa056c10340d3800a315401b815502b6034c116ccdd040f091405640d380ae30e40238ccb009633ec31e804101a6001462a815703e2081c3c780cb0459081e0208073004604e4644906f1a1905ee0258cfb01a6011c665805f00b231b461c81f1113d012e0338ca300c631b402e8c3901a6011c665800518aa0e441c5804b048a3374147826303e22de422181391a19034e069811d9872046621d84390f8e344c6868ca30187424406140d3a21e017467d842d0856344c81d8d0c808f011c61c805b0485011e023815902b610bc67d80691f6d011e0028c55006e443c030805b00d201946368c3919f6126c025824519ba011c31181c301a633ac1038a4e81a7328c67d858d0b0e164480382f70e92322468c850f1a1a14fc28b84eb1831030e0988c88808f30e4689820b008d012e01b855c808f33ec68986351872126c0028c55095a2e0c8018465004641bc6444005811e012c6368241008e00146654047823230e40e280c3009631b402381f509fa33ac8038c8901a6017c0988ca281a7012c5d840478186046461c804b18da12b40ac815b1f6e008402380730f1e3fdc0658791033a164c2c3808f092e05540ab806300be33ec65183f50c7a3b0420e811f023a2cbc57a80930efd030e08c8c390042012c60f814f197205ec689843b040a030c665804700e602ec06940c3809631b4047800582b6055c030800504f6030a0bdc04b18da023c0bd8ccb0f420184017417b997209041c8808f070a096408c8c3903d605ea120c1191872023c120417b823230e40238021009631b425685930b0e023c24b815500e61e3c0658ff707fe055c222845919f6343431e8ec10efa10740e8830b1946144412e817a8233012c2638c6c809712b42c98587011e125c0258c390232126c67d805d006614c422385ff081504660258c39095a164c2c3808f092e0e441c281550b1a164408c805d00b233ec65182a904b23ea422d853f17da343208cc04b187212b42c98587011e125c047839102b20e140aa815b0a623edc48789d104b2025c4b6404b895a164c2c3808f092e0e441c281550232012c017825700d2194467d444d9a1a04e4651404b809633ac08c832d9132019409b8ca2809704640108081011e09f4025832d07ea33ea086ce170c8a16342c880690a72108c213844d0a81012e02180b90b1a16440ab82410c9609f475a832d0656328c2a38cfb0096126c432851b10522d8c4ef810d0f05046666586b7011e0904878900f0231090625685930b0e125c214842f087610e467d8d131a1a18844108fd70012158429d41198102010c66585ef19460084878878f1fee04647bb826319f633743248241207a130c6894241804212b42c98587011e125c1878ceb0f3e344c3e28cb90d7e09023e2c5870b223ea401f862f02d2110c87781c305ea143a3cfc64909871b3c26145ef9996010c3cf87c721e21e3c7fb8f7719f61fac06585ef06161f123f5c6370c76344c68e84451cc51f1e217843b087233ec68990451a191f163c78ff702b2055c7bb8cfb00ce04923cfcccb0d6f07d427e81eb19d632e48038c890e920ab208cc19d0f3a032c0e881cd017e17d408c8006848307ac21d86370481194624d82a889fb332c0fc8d1289f310bc27e44c780ae3e0a20ccc6b085a3192196c0690ca10aa650c8a67012e2b2a124c15902aa0922126c15502ae063a0d9c1b3197a082c66441b383e207e466d406f80de16342c385eb1bb2009c01786c702aa055c87485870b1a17ac35985db02aa2824020800902b229240d98a45020203ac63c8c7f18b6321c21d879f098e31dc0348c7c83670e141c583f302ae28941ae8a470222055c512858d07161aac3b68a43149e42c405e8c5c80df05540ab8190804f00bc0048c2d004e308c030806f070a0e441268257055230e4610822b00c630c4615805f184e055c596889b185206cc3e280cb02223b02154c89b220d0936037802f004e308c0308c2b185a0934037802f004e)) (q (ReplayFast.packedGroup 6 0x161c43286170512039c05f8d110cda1b24244804881cf07141448043000a3424336905f21f6341a05fc009084a0012043c635086a010c0028c3f1886021c3c78ff70836185c24d8c51084a313a043cc43010e04dc62540bb8c6a10d401780410012010c002839107160a3c05d8021189230fc6238871113e1f5c62788270cda1b24212841d0186314428a8c58817701b4017806b0c6a10d4020804302ae01cc3c780cb1fee107428880bb017e318205dc4350c6a00bc020804300e61e3c7fb841d0a22032c1c58391051e01b40358157017632f405fc8951d8102ee31a8043086a400c24d80050b1a0e2c4568cc50cda1b24073409d805e01040048043000a336c6298c6b0042090c039878f019602746508065199218f4437409d800a336c6358c53005e001c034806d021601ac325809d04ba42d4364811c813b001400482430c9601043148015013a08840e0409d800a19b4040802100860e142c380730f221e3c3c987991fee1fb404e8865054e11cc68b86b30091001e034802f0082010c00283910716055c80a86ff044601cc3c8878f1f4e3fdc12283f50366097414781d700ca001c66d8cb718a631ac650819b047a089c040877f0bda2cb408d841c800f0fd4017804100861bfc039878f0f3a3fdc80a8635083a02ec62f8c45191a020405f811b023e253400340bb805e010402180730f1e3fdc31a841d07ea1e743c8819b0176318c6248c9301021dfc08d80be8177010c3ec800501761b0c17e8c4e848b33dc66a81cf10c632ba111d015005e002411184350487081c2178d02844733dc21d82fd19e1081e21a8433084a342a0d9c11d202a0bf4002411d808600140ab8a4f144a290c03780bd14ae318c63586c318cd033e30986dd18dd021e03990f10fdd020e21484891f5101a61c5802f00c60e44034828f0086001433686490d621b240374043800a010c0438083044618a408e802f0012033c0e182f503660194103820b177a321a103c087010606cc111811d005e019410342238446336c1028caa8447082c0fe8cb68107021c0418027185a30dc08e81ff1851081e0438c9319b608146558629023a00bc0048449026231e2067c0cf041a082c66840cf90b6336a043c087040e0474067802e84130d7c094411d806e0472103c083040e30b4614808303f630bc2c6838b0989081e0418047040e32ac88e879a840f08040fe8cd10c8a2da2023d107197a32ac0f58c2c80870014021803f008d010e02180830482081c6178209048630da103c0830086090410382430445081e04180430482081c121c6d5048509061208c29185607a461742438c9609f485a4241848208040fa8ca8848332fc0f58cac844733a41028cac840f08341034209840608346144207986e080465b411d8c52093c0e04083810605542c6858702ae01fc0c8846108c617aa069c13519cd020e0198083040e33a408e80d3196e07a44238cc8823b020c674811d19b607bc66442078106081c08e8209197a07dc6684209841207cc65f411d80b60472103c08301a6081c10181ed108e32fa103ccad03ee211c654414f891e408208ed0cf005d034e01880468107020c0168009049a0fc401740838086034c041807b0a62069408e408380b6033c8818082823b1174884808399b6020c65e40d3872216341c586291fbe070c02381c105ea093c017805700b60a3c33680d30d22039e061876c81a7161c2c88fa902d2116c28740c38c8e1ac2023c24720cd00a631690ee804b09740734005800a341408e80051a0a009422b8c3908a63434014813f191100a60148cb9007e0014682802508ae30e42298d0d02b205540a1810105ea33aa014c029191200f40028d05004a115c61c80210052322422a8d13040a18542208cfb08a634342148155008e346443a88791ee23e9c6518b890369011e0148c8902b20554286810280530014682802508ae30e422982ac804b00a4012804718da018c02b805f0185011e0128029008e328c02c8067187233ec21a84331a263434848874901a5011e0a78046823b047462a414f829e001468286d109ae04e42f48d0c829f02e40a78ccb07220e2c66e828f03e20a120a7c025005201a402d8065018733ec61c8ca3086a10cc68980c31a1900960128a4a81cf032c0e84025804a011e03f8c38804b011c0128d12808f00a400480051a0a05542c3859102ae0814106820b197233ac66e862f038643bc1f8840d05ea06542f4850e804b00a400480051a0a074c310802507220e1466e825703fa226c65c404382ae055482b4029808630e401480768087056c0ac8029008e344c7ba8435068233ea014c14f18aa056c0ac8fb71972011c6898155006600f461c8c89040a081c2028f8318da00a421e8d0d000a1862014c043010200a40cd90f111a62854561879101ce1dfa103c15b02b23edc0238d13006630e41c8814f070a096462a8155068233ec21a83fe839b283c52e8097151d053e0028d05023b00e42459020821b0e441c2815502b602bc059803704a5034e1f18c88808f0014682804703a600ba023c0051a0a1884012c63f0dad0016002807f004900160698c6d000a33ec24d858d004a011c65c859108ba116c6898d0d021a14c402d80591996328c29f81ed0233145c5c8410d81a631b40028cfb09362372002c00518aa00e4012844700ba) (ReplayFast.packedGroup 6 0x5aa0ecc60d054e076419d42ab871a0962154c25504b2085c15f42a78e461cac306428990261f82142c5750afd09ee1d290d884d30e7c7d241b38e1a06ca0a7c62b029d04662e18118804f186c01341738b9605ca133c3a1114d093e10287d88493013480e4247874a076a067c3b7019d03061d480c0848b01541934243807a0bea11ec1f31159016e315805a847700fc2ae422d87624222111c5bf2195088601f81bc82130f4c084876c840f3f4c11841db8b5243da0e8c5a90f2e43da0e7cfa90926094207ec0fd02d506ce16580ff0e0106062d180ed07520582096c5d10259056e2d784cf0bd5053e20385bd047504767f381748237172c08981748233152c0dc40e788d216842c040cf8e0e1d82060c5ab02c502fe34c8fe28177176c0cb409d8b9a1db41df8b8702ed02663929082810f0f7c2ec876d0d52420a041c3df1f9101ce1e0829504220f941be830d04d101be24284910b2901a631281ae80c30c7c1b7831c80bf06041ee80c880b700f480240459c26386c0f58d3680831b2c04c402785c206d2012c0090845008e43e81d0800f00140038023004e016c01286f3186100960118007008a30cc0208c23004a30d46168027008605642c6859102b6104424d842b113e30ac0d28039003a0194613853f0231016e0118007008a0094013800500b61194249405b800e008c0228c33186e30b436180411846009c021800502aa056c02d822d1856098c45687d3092a1fb405a8221054d016e01c8026808b001c0118005004e00e40a74041800e008c0138005008200240a78007004601040318c31004a30d402f8c270a2e16342c8853f0086161c61985eb0bba2e52020c007004601140134023808200bc037802280830094021858d0b22017402d805700b214fc1c58391051e055c5218a2514a6044c6498c9104c63172012c02500820174227808280830104012c007004a0182020c025010620140378069004a010c002805b00ae01cc0208cc119e2319445682630d861f4c3f682a70c4e124c11081c1039d01060218069100a0e2c02d805700b20054002838f0082319c6308c5d085a219c638866d0c8e189c82e8fd90c1901060128069100a01cc1c5805b0722015c14780590082055c28183f5008600142168cc51932189c7fe8493033a22b42828c4f0fa23fb463f407380ae335466b8c63085a3ffa034c80500d233dc0038c3719b6009402183910716340c041805b00ae01cc20c828f0da6076a041d0c9005d009622d802480e7016c02b8cc9113e31aa037c009005a00ba012c007000a0094013406988b201a2030c0050926009a003c06f000a001c30e866d0d8e018424a869a80c30014037806102aa056c0578699015901be002800700c200bc00a861d0c7e19b430686c7071e164403786e90dfa1be40e190150d3901be00a861d0c7e19b4841406981360012030c009007200ba024c0ef01da283a022c157203d008e0118004800f001c00280258072008e24a9020800f01a40178009000a008c0038223040e020c67b4007800e0124002866d005e017c03080690082010c0128045189a330464b802100e61e3c065906920b609740618cfe808b010c017804100d2001c030805f000a19b40248023004a002435e804302ae0084039878f01963fdc0378c91008a41a2037c635000a19b4432861700de41a412e80c3084a3442037c005084a331a012ccf718a6332465080210c7a219c0398d170f1e0094061402380920014336802f000e017c03080690086027405d802319ee332465088670186345a011c069000e0274017805f00820024021806f0fae413c41380730042008c6268c431882092431a861718a101be0218069000e012404e80bb000a19b4017805f00c2030c0378cc1192e416c67f406f805e001c02f806100820024021806f010e0084039878f1fee02fc3618cc51932219c68440bf9926219467040bb805e0184020825d017633dc6608cf1017e41a205dc02f008202ec6298cc9004218f484240bb805e010405d80bf20d232f43618a56817f00bc020815502ae1f4c3eb87ed209e01cc0108c49031e1b0c1f082aa8177313c6628021222241a204ec4f91a0610d46784049800a19b4017800700be0184034804100120274024802f002a0014313860c813b001436486b30086191c0438cf7189a330464b8cf119fe008421d911120b5021e021800500de00840438243199232844338d16810f10d487a406f98a6310c6238c59086a219a024c02f000e017c00480490042310c09b87ef18950126021802f008201a4003806100be1acc00286c900920024037824319924294650406f8d6600bc02f80610082010c2c6838b086a18d4039878f209e032c7fb887f083a19643b686130dba333465281172079012667b8c4d19e2008421d90f4800f01a4003804919ee319466a8043189a001404190f10f1e032c4568cc10f261fb4314802f001219b432580bf19aa010c0028cf10d8601bc52b40838876020c6784049800e01a401780410012010c04e84350c6a02ec0328087004201cc801878f0f26413c7fb87ed10fe0304020806518ba21946388c630c6a001431480430cda012480880cf08bd03060178065000a18a40048043093601246498c990cda192c05fc6c90d6209740e082210181012631a8041038a00143148015070a))) (q (q (ReplayFast.packedGroup 6 0x2dae60f8b6a983b3d7c7f74455876a05547bd845507252dae53b8c1d18562daa61cc1c71db930ce6f7822f1d4d09160f98244985f3b4c1878e6e985b0f1c6de4c2b85262922614c359069e291a612cc231b1204f471f4c1f983e296c14f8a4298473bec6c1813f1c7530862e1851c8833004420c4c1f852a0a645204c1d852629825f6c871214e0bd2421c3cb02a62fb237dc6fb10851f5e1ef87d6914f16dc4534235812e19e411a824698330dfc3b641db812e19e40ed4bf9838e399a135c29304d52ef60ab8bbd03092bd61118f5b1f7909ae108826a921f161c48780428b272bd42c94bed9ebe1fe4403817104ca0c5a30ec61d0c4a1d325e3c0d707252d961e48b64978318747bf4bbd81b60e4a0f1c01705a2078a3ecc3df02aa0ef43ec489b87be17b4199d0ad0255036e19980da912b0f0444a402d805a408a261c00b0985031600580090189101620285948d871b0c106889a9763385471082050d850d0e0d4801b002a049c1a146958d2a1c0c3b047d782ae1f5a432c3c906920b1443240db81b62e6e37282d4972b0b145c4c3c910c911361dc844c81fb16e41dc80a501f905160a2817497071cb40934b798762257e1e6895e96ef0b1442d4b71876211425b6c6eb0e952da612f831696cf03bc8634b658f7a1ff42c94b6384220e7c3bd42fd8d220bf22c9c2c50696164a3aec3a30eb92d361a582e6967302940b542d98fba1dec16c82328dc31b84186490b8776242a598c34706b52cb61dd8392912b0d1c44a45b58b6a2cb424b485b8742216c4384b2f8d0a1a54153470187be055c7bd87010ec907560ea80170026031a4a6c72712992cb61fd84d696230d2c18d47018d0a1c0257ac7fb13bf1ebc1334789874205443f887f7100e1e242bb826693a33e14133496f872606ac161896d874203ac433826692d300d4080488b874221c47c2888a92c70b4c19d4961802e003405745d78bae253205fc3bb017d257e1b083f288a316dc228489f86ee0b0c44f485b81e6216a4a9c2d1067925362b090608f970fd43e5480b91620262172c2e5101524b600c800f015922c62dd88b0921f19cc83f47d79ef61f5a46dc3b10ec522c634988ad8e061d7a455c5bb1fc61d8c341869320c9229e382875e8987002406341db9fa2130c0ed47cb80aa3e2c12242878f961ec2044c2870111227e19d81c504d513862b5875284e70f141f2427185a61bec270407d84e601f2136c27106e209b244dc2011c31226626b8000912b21f440e488b81e64202442c7090df60c3243fc5ab04cd21f687583e490eb1c243a9487187421694079816085eb0f2417a486f838e3b8c3ac8ee490cf1ec43fa82e290cb047c2e5831b1e4605d2431c2b31f1d216e7c282e6908f0034009807490871c2430646c58b560ea436280c09083006400780ae861b1ab4186449f82ce127a058c011001202c2413c6ab058120861e083e488bf117c08b811116c91bf6791831683830bfc1f581c083b30b2c38586fd03b1204e1d58f8e8fdf0a3c3f6c64b21351fae1db8f908fc316d47da4089811241ea3eccf7b0b7e3ef433687008faf16ec7f186830e010f8e1f18076814f16f41da80a68fa71ef43e5c7a90291127e1f5849f05fd1f1e1ec903487d70bfc316830282ff05fc1f547c5842209ba36ac5cb0a9e1b523d3c5a70cea1d723d1c7c106f905163de87a9028908de261823683970d3c1f241c9839607247ac47a18bda06423cfc5611ec50c6626483188f3b1ca419e479b8cd21d4a3ccc3ab05760fca118c4c304611e4e1018ed48d8b1edc362479187a60fca3c7cd751ac2080c6be42358f661f7c11a411d8b960472395c5a50e551bfe37f8ea91cbe362a37fc6ff03f2081474a477d8b4a0e6c395c0ed02c11c0674990948dff358c0f68d728de70f3c15783f28daf0ea47b5445b89c61c8437e845a8dab136c08e46d385960ce21f1c05907c51b16455875c855b16e415646c39a6634e41018d3c8d7b045c73446b789ce165234dc3a90f4e3daa34cc7f90f5919466a087591a7d19160e383511ae918661658729067517be02c812a889f0f7422745ed8e5242520dcc54f0371164e088831a863b16e418e45918f961bda2c5c2cd0601113e35786ad089d15fe39490370ec515763838222810f1a9c04345478d1e3ef229dc68d1fc514e634882528a6306a422a450d869a269a281c5830b1513f610d839289f30ecc0dd870b06011136055844c89931c5c84a44c783761316385830481f705641668f6c814f03ec05344c38fbe1eca039c7bf1ebe1f043f2881500e512461d9868b037609620f0c06503c111d61ec82cb0cd2116439484530d4e404419d446f8b9a3fba231c5f921a90c9e193839287070e341c1830088bf2fe40898b4c88b70b3c3744459859e1bf47ec4455859a0072229c70b0e99113e1d98f6d1ef60b3c306426f9d7e0f2c137444d8b7a05aa224c0090066109c232444788da11bc10f404b8b0e164c0258496888b0b3c1c94443823e05c2155c2ab060d0c7e1d9831e888306ec12a435b9ec20f92176c3b305da0d6a212c039081d106600b812a880b1b8c30643e380ae020a196c0c321290b762da82dc864f086c358431f84a60bb41c9431d81fe05aa186c6af0c190bf61dc80ab04ad0bee3e180e6806f00dc3d142f5823e172c0ba42dd83320ab61d980ff0156) (ReplayFast.packedGroup 6 0x17961138dfc8a8b17542ca41a187561e420cfc19f03421dea295c3ab19f511e64198476883b1ec442484ee868317440ad43378c8e1b2c85a428b8bf2180434f424981de03ac581424596fa03b457f423d9b5a35ac0ff8d888417109402d816a840700cc40d41b19dea143a0c9c1ff0306080c77c41839e3a07ec787416593ca24f405e898081971d947de85b10325013e26d9079218d01367c385de807700ec84e4031833a1f2a011c4cf0d9a02cc1058023048a34b2011c20b099e02cc36484d10d6609240188023009a34840c1804e809b34bc308804d009f34a421885e91a5501367ca8d2504c6032a011c20b099e02cc36480311a5e184412484d10d66008c69481831f2a34840268d248047082c26780b30d9200c4697861104921acc31a80231a4201340278d2502ca17a4695865510ee3fdc20e861720fa14446918d31066e04a20b2c20b099e02cc12484d103162abc6828a628047082c26780b30d9200c46978611049213443598165004634941458a78804707cc02a802282cb082c26780b30d9200c4697824909a2298c55f82951a0100c6268803100ae434a018c1b109a2151426780b30416092436686c90d6600c40b2803308160d043078df91bd218d411e43418a8a3ea430883411ba63adc11ec1f304790d06308854503fe0d046f1863704790d0631a84310bd2379411ed059047905966e284311b8e00cc2b484088063133c05984d1095a1acc01881ff0c2a0d0431b804d0cb2372443c82291f4e05921a0c61503fe37a46f182290c6a1fa40b24031899e13440188fa91bbd00c635986110062378c6e2804d809a0d02018c61109a21acc31a84791b8637040f980310cb221dc7fb85e91fe6371c30b8dbe88f318d430884d10d66013c1a08dd3006241dc2f48ff31bca185c6e7434183e6098c01141b189a241420b2cbb316122ed40d88ff508d216a41d0802b02ca11e2127c2291bb509263688d27048b134403f420b899e02cc36686d109a21acc1058df1189209146f686490682107c00880671fb6374429581391bdd091612782448417133c05986cd09a2179462882490416292a124c4d1099e1b3405985e518a209240598de703e2292a628c43519fd179626780b30d9a13446818d070c920d0420f80110012173c7ed8c5118a63432295c5e50a55314621e8c510abe1022628c5cf18a23436204840b07ae34263158cba9a0f37dc2f4843d1be9340e26786c909a212b45318ac1157e28542348d030cf62b241168aaf1a0b0a7c5254d038b5211f467ec8370f6e091a124c4cf01661b3436486d109a23e541248cfd1a0617a46fa843d1495340e26884cf0da21b2436680b3049233f421a8a4a99fb37fc67e8df09a032abc33d822d159133fe21985e91bf533f6520822919f909261248df103fa33f67d48ddc8493081410582459f523752065c1f30c6e195c43b80cb0492091469081831a5133ee1b1886299e333c4579867b15a533c633c867715a933ae5378a57053e2aea011c637004533a61e28397058a0f94421881499cf03b4143872a8f8b02f43e24ce5876e16c47c84ce387a61db24abc1111fde0d2c3e9432787663db419345378a6e2e12286c9570a1a2702670c72d0249337e429852699bb3cc466dc7591e6508d60d68234903b045c40e4cd983d235e266bcac709762b4a66ac3ab18ea0fca668ccd11ade365c0f48d7e99a3334410081f51d3d334675881eb1dc5333e2608abe999b1d647774ccb89a617aa664cdaf0eb236c25bac67916e9331e1d88760998b16642e1909f218d33062d9816a997716b42af8f6299731b5c8538174996f099c853811a9017229c84a8683101531ae1d8853a8383167c2cc8a1b038231ac5108b710eea284a65ac643083d31ae2cf81c10b32286c635868d114d2e1e05e8b8684df02f41374caf8ac606425d8c3a102c11b0e3618bb08c330d7c30c447586be11d234ac3bb0d29110e1e4844283670ed40d940278056009a655c3a121b932961c880070ce60e1412b4207873e081a0e8c3a503a1328e2a889bc992707fc0f38ee699170c0485f82fe99130e940b14c8786fe0cf2634c62118d131fe315840e98fb0f1408d4c4f989e28a263cc011001202b224ac0390815109624a842498bf317c6d681f31af531d61c3837f060131c606c810298cb068c6324c6f8b7e1d9a636c56b08c9318e1fe860c838316742cf8a2281f3003416680f903810c761da831c98b331646314c6b8b3e166c50b4c6980721032633c39b02c531960d3825298c73bec6c482011d4d31862cd8599159930ee61d8a4a898b3ea42038fdd0989317e0f8820b1dd5316e310840c855700fc15546b79d4e3b4c0f58d88859f0b3416786b698b331646bd81e71ad531660fe81f11d35315e5138a07048e28ca62ac2cb07b20ce2627ca7505ea2a02592c59d0b3e166c5924c4d8b3a166c56a4c4b94962abc14c8a78988f1ebc1234c459e4a3cfc21a8da491430ecc4504c438c4e101a212c627084931061c3837f060d1cc61ec873112c530fe3dc81748f1f30fc6218c4103da08143c74c43987e08340fb878e988335940fc8e96987f30fc62081e904021e3a620cee103d6365261fceaf1d3a07d46b64c3b89762932615cc2b187607b41028d7a987735ac0fc8e9a98573b146d681eb1dd50aae1d98039007a0aaa60fc2f51539)) (q (ReplayFast.packedGroup 6 0x6940d487e8889715a42d685cf1202225c2f542ef85de064c17785630b9e014c2ff80150036182c7e389710e2a17ac0968727024a1d2c225854292e30bbc2e78fc70ac6063c48085eb09be05542e786090c0a005400c842309961f8a4a8c605002a134421149018ac6173c00a801b1c02338465948978c0a00547d542ef918a233402982ef031223c4096835507461d5447288b71192054c1e2811b02260b143b887bb0f7a3d7c3bd88ed0ffa2054355831707ca097c46042ef80a623c44598897031e006c0078101034a005400c85ab120226f42f6889b0106266c83982ef022e335c4a84901802a006c2f690951136020c06389010ee227e2480c7170b56099c3d687f90ee220744d440c7802a006435580c6912f063c00d8015003226342f6812b0106031c355889691fb153c62848e1858a222a46bc3dd0d61225e3b889968d3f16b42b485ea861f03b4077890080a7014c2b6800f0ad217fc206405380a643347de8223077a055446285b1001e006c0838189031a05ac47088cd116e1bac2d8863706aa03bc1cb808f0ce6182400c84ad0bc6123c238859509b2054c46b88dd0b4211a42e6847d217a20c41bd889680a72314007801b020225c447e88b311c20e840b681a7035203cc0298c83031e0ec45da4053908205b42d8872b0ab2153c3d68f5f031e0ec411688e50b9e17ac187805313990c3e0c786090bfe069c0d184cb09a21a7c128830f07d2034c7bd40538b9a3afc7f788c111920d8402948fd8b621c1428788fd113925c600d800f020216c42ff88b70ba617ac47e840f0bfe003c265840c91fb248c47e494d899617aa380c3bb0e0123f62d885ff001e1c1428788fd0b12102c4a5c4d10bd5248e24488a69083003c00c80ad017e2102481c12d119123f630485ff08a2229c1dd869e861f003c0d381a30032063c05783f104a10b6e0698f7b07be063c6f4830f05b6006c06981a5034e00540d4839307a20f3c092892312e2044473481c7129520161e98f7a861f0c3c16d801b01a606940d3801503520e4c1ef83dd024a23d447e81111cd2071c47c430f834e034c0d4801b001e37a408082db01d60e4c0d28e39002a0f7c0928e2b0222045c18a830f12711ce62ea894c861f1c9c72542ef86960d3c4c642db869637a41a8894a81a7069400780150036055c0aa8de902022e0c092890301a6248c4808111192a32446398311027a05040768ca7184e32744ca82ef100a1cf42b58c9719323284216898e81a7006c00a8157170604940d281a305b632fc6568c9518f60c541708cef19da1ce406942db834a068c4c482db191a0c3c654498998ee0c3c6394903803600540ab8b83024a003c0aa8de90202249c481898901d631ec639813b0226320c65789a297070e2c0ab81a5002a006c0d48b829bd3003c00d81a903460c0417f870d0205014e0d28015003606a41ea902f06763dec39680529bcf05541de8f7a97070ce45c1833a96230b145884b778e4a1c7c38888a6835f0d1c5ca40a5868e2dda04fc3d5042e05541dc839305a20b4c0d7809f014a00726f2c4b31a35378e6f18ac709722b026f1c4c1096a2b72678ccf114ca29bc33a8a709bbf377c6ac8e79027a38b26efcddf1a9604dc7224ddf826604c46c84ddd946a12c45194ddb95de12c456e4dd1802200240574dcf850e1b5a6e4c7550b4620326e1ce3f1c52145c71e435b9d7e0a541ad472f8e661cbc30645ef8bde00347f9428fa18e370c08d41af842e0a3c7bc81af04a1371e2e88ce28cb7196c28747d38fa605d26e2c5d10b6211fe23f876c970f2e1c75f44f18b4a03cc27846d582261b526e1c8490f790c4e189830f1db5370673a83111ccd36fe7b780829b4b1d8c2c185870eda3dec04c4d7d8776242c34a87650d0a183223fc64708fd04b6394812c9af3018c2104d738cda19243064d6d8dbe142438a4d698ada19a43a54d6588a2229c1c0837f1fb21aa43884d6189b6170c28f4cb38b9e32ca61fc5c7187e177a3b3c039084a103c31587668c03108c30084709a8318cc30986569a7f14148604ba78066102258dcba71636025c5f14d39921e0e4a69bc03f047635a47ce42498c82096a122c249048906be31481ae9a6300348204d238e620c323c9c35d1f85197e1d2872a83f7197c3c981fb03fe079c77047939a4607a43c94d2f8cd21d42692c1fd03ce07fc6be41f19d2e3a840f88d649a473b340f68efc850b136c0768285101d34861ad8c7c9a3b171c2ef4d19874a08ac0b141db874a076a68ac67904f5184615786109a2704f47174d118b3e20f2687c3ab18a5335e07582c512da38a40f38e26999f335c25f8cce9a1b1cf484a4d078aa21ee463e4d0581de16648634d0387c209e20c9c3df2159060e0c981829a031ee475f4cff81de255a41ec5df107a32aa3dcc7b90bbd33ee1e58cb698a70d8c1f94c51822e339a624c351035a0b144b641a186ba0682605c0eb02912ed61e983928d1b1a347de4b7d87761a3c3b04b098776302a278c8711c4a13c20a6c55900e20532581cc7d02261f4a57fc4b31f352796334807a93030f4c85642fb8b9a054c26d82fb18f921de1de816a90670eac41948658b761faa3cec2cb07b21e72419c2cb06ba0c0a3f4c3cd06711f2e33486d88cb31c5c432461987b2186231bc5b11f7d185e7858ea3045e37b2308c3cf2001) (q (ReplayFast.packedGroup 6 0x69400781a300f201d437f4079832a011605a81a9117601cc0d280150346006433490d707d21aac066804502ca01e43b9897680f3261405e89e88037181400a8427016a22ec03981a5034607ec1208079003606541a1866905e607ba00dc8bb00e618142ff81a5002a006c0d181f10cd615b4096812f03fa30bc1a689bd0a2e39840f48e6683e322ec334835903df26c44db8413137901e603981a51176068c0fd807903cd02d645d8073034a068c0f781fb016a06541ef8d0d215a19a40f842f38a1a22ea120c8bb00e606940d18ea31d9e07a477b41f1917601cc007801500f6079c44b8359048102d60f781a903e2174c023800f00360624347884102060ecc2b4815b016907c645d8073001e0054096807503fa0d440f341ef8352003c00d844b05e63f3a0d4c015003606a41a181ef06fe0cca0f7c343002a006c2258124816b22ec039800f003202d40f8891e835322ec03981a5034606a418786fe835301cc0d281a303521d243a1873d060a0cfc0f78047133623744d641a9917601cc0d281a303523a9c76981eb00f236220d4c8bb00e606940078015034622dc7198e3703d607a46a28e3b0e8a1cfc4f281a891bb1dcc4d348b780e601e409a813f1aa506a60d481a3032a011c2e88c19060d0d0e1ec8342913701cc402c1a7034602b41d682530ce6001c402469da1761a7477881eb1b691a7610281ed1afd14361a6850d0ee626b2304c1c70222382a1f4c92912861dcc49e40c79226031a1a1c7350e5217b41a143e7872e2632120cca3138107c64b28907012e26ca039c0730d5607c447882410ede23b2120c07303e218242ff81a5001e00540d188e907ce0fc41f78805055e01d434e8241000a256c4a3867712b10f9e03983dd03e2003c0d380150032011c22a83e885df226c041407380e6182430286b0832b23a40ca877305dd06564e48775140501ce03981f1056a0f9c1ec88b7032a0fa606388cc832b17b40ca43e783e223741f383e911e10f9e14881f111ba22ec34788f1118223941ce835907ca20547af83e691bb01cc15a88cc916f05541dc8f7a87cf0f9c45b48c98b5a252a039c1f111e222f44608755074e24b4466877311d21a3c09688b711ba23240a980bd00e63afa496c8c1117a084414883ef089622dc13788dc908337a4023468f8312031a1f4c77311d10f9e75f88dc83e3244c45d83e7125a07c44b58197057e0f6c7bd41f187ce22ec0d381a903e20fa469c41f187ce25ac7bd81f1032d0f9e1f783bb104e0ada0f8c3db056e2544347884083cf06940d181f103ce0f9a19ac66d0db10cbe19a832f07252e0e317803a8e471c8c169833c90eb188443a4b318b4e11a42c049f98ba6063a4e6c3bd18dd252e2b3894a82570034004812a8307060c00049c58e0a359246bce470262364a0ecc35f03b1079e14881e6913f152c6b04297852e1f123cec5ad11ad1e4e3638bc08de7157c65946e1875a1bca24fc3cd0f250b661af879c83930e7c16c419d833a07221b7c36f113d078e0ac81e287ab06a4370438f876a127a0ecc3d503b10b3e1c782ce912b0e5c44a49a98baa1cbc3b649978baa26561d883d308fd263e16986e8868706941a14955877625524bbc977017a26da305c3dd072507f64d4860b1335079e0d281a303e2079c0fe8d74931b0f1459882f493131bac05249718eea244c47449558d1e31924a8c1a703460eec347825890833ef4420494f8a760ef40cc492d87d2243c7bd491f834a068c6ea8de103d237aa489cce5008d240e6bb81ed1b39034e0758dce818f031c2b180d292030dfc85640d3808e034c6f4837f215a031a069c0d3018e011c1af80538b9e005400d8193024a15042a1858500a60b6a069c727018f0f840c780d30ba21f1c00a801b018e04ac04140d381a623c247cc5c71fdd23d614a83e48897055c22548e5878a0f0449348e1852a074246bc5cf0abe17aa43bc7412129182e3b889ac88970f7c7bd43138b7e21da177c76f138907be0f782ef1b8239b2177c31506263b320f7cf03062639d2056c3d3001e069c00a81a9003202b41d88de70726001c01786731fc602d2056c0ad034e00540d483ed03dd02b605681a5034622ec0fd807988ba003c00a807883df0e4c0aa892d005d02b630582ef07da22f41d7800f003222ec22580ad03dd23160e38e68889706940d1822f0456112a0f7c1a50346231411481f103de374a462c1a5034622ce6f08d2703d63752177c1a703520bbc1c94897834a068c62c460b800e182c7bd47e99a4a1bfa305c30f11760fb40d181a503f618242ff8cd10d8e1a72225cd6303e207d474a43e79b0607ac766430f801e005403a42ef801e005400c8155015a00ba16dc6090c0a235c3b640d38ee223b2029c9510bd5011e0d381a905de011c1f883ef07d2034a023c8c505b6003c177818d00a60054187834507ce0fb41b080751166011c4ad895511c2253a023c1a5034e06a40d1804707250c3e00d800f0202005403a860b122623e4187844a8c17003c00a807501d622ec225c1a503460d5c0f88e3b03ce38e216dc01b001e0bbc0c681010316014c0d280150352112c09388c5112e23d44a189390b560b6c305892706c21fa2305c1a50696045c66b891e85b70fc41f7860b05b6249a44bc18b0896063447888e5116616ac65b83c91205034e06983928c17) (ReplayFast.packedGroup 6 0x1b4c2ac88e2802f425439986a707be174435587351d9606240ab84730b5a137c2ca8fdb0016005c04581fb00a232ea0fdc6cd0da21b2423984a3020242bc7d48f5d03f6008c47d809712911a6635584a30d31153635584a30a9a1a62429c6a9083d1a66469883f1172237c46184af0d01153634c8831094642540c48717170a239c1fc83f507ee234c47188df116a16842a685c902a2147467a88528d33174441884a30b5a17ac2568699212a06245c288e711a60fe41fa83f711be22d42e4855302a216a42508cf50be51a6641885d10b5a17ac25686ab107e1a6449d89e30d0225fa34cc6ab001e23cc3aa85a7117220fc2e581130d31217642e892e912f154c42048958812101c0048ff08da7062436948318a9220c42b486d2910b210448b483f87860f14490432588aa0c9233fc67f11ed20c62b18549031222e442088e6901700e4660471d93fe21044a246d38e3a22d223cc4790da61dc441885d10f8e26bc1e2880a906320fc7de867304461bac1de86d30b6611e41e286b308e6128c1fc83f70ba21a3c86688850b4211dc418884909da1524665488592fa1a044ee485d92f61a044e748418b96156c7f28c7c907f11e4387c16d21d111e623c870e906f1804005840a88f31b4c45c83df0ba21db43b888f30b621ca43f588cb118e0f0423c480b93d60fd41fb85cd0d02261c1ee90ad13fe12847cb82f488f316a41fb82670f2e1ecc35d84788f2f0e6c1aa879704cd1a0605e86808e231e1c25046d3894612f425989ce8d1f0f740ec467f8e5e24da251c4a30cfe1a3c25184cb095a1b4c46c87110ee223ca388c5b10e02062445f88b5012e19e42d4847b106e1edc63346fb8e2e159e08b88948947128c37d85670e2218dc4a2818912391c462b386fb0da60f84251815d101625142d887109017159c37d85d311e620162d885ea8e2327e42f545678da615242b3871d0e211cbe1fc841c8e3b0fe4471841d8b4a03b420e877c8e23128c387c70f11711bee25188b90df61c3e0c488b48df7128c45c83df0ba61b4c37d88e30ace442a37dc5ab07f203b43be87b1109213bc2a790ad11cd1b4e467818b0d1d1ade22a88510a3d1a3e25188b88c0b062c0c688f6894718142b683f507ee18dc25684cb11b2237c2e684a311860f740ec83bd0776128445a88bf188e20ea341c3bd03b11a061fa83f70b9a3e640bb467f89a223ba302c68309a2132c25688f30cfe274c4ed85cd0ee218144da467f8d06134426584ad11e619fc2e688de8cff19fc340468391e615b4341868f0b5a3efa347c75502a60fe41fb86d30d1e27b448b85a303021eb440785cd13c51a3e3aa815307f20fdc2e581130d1e24542d5880f0d321eb41e4812d0d6d1a3e2e5815307f20fdc2a78dc90d1d1b4e2d98fbe8d0715b42e785eb0b66165c2c2879d0d051ade482818113411a0e2e788f30eaa15b41fc8981215a1c9c1df854102161a642e689b9122227743be80ed0f6221243b884f50d06279a34cc15307f20fdc2c087c302e91a3e428855a8d071bac6b446818eaa054c1fc83f70b4e203c41684770cea271c302c18d0c0919fe3b888ee8c1b16bc4a646058c0a16ac2d3890c8c0b1d540a983f907ee21743c388df07ea0fdc25045ff87f20fd408f851f10b21f0c17a459181da13ba2bfc3d903b1156e1fc83f50226147a251c5cd017a0fd41fb84ad094620fc3e18ebe89ef0eac80b44f389e615cc27b4517876e1c1c2bf450d95aa12c456f447f84ce1a64588445587ee0fe4406444b8d0600fa202c5b10e8e1d043b1837f05190fa663a86d286870f4c1d885bb053d07a60f48d9303d63ab20f4c1e903ea35aa199ce9b04023b7a187c30f01d603bc591430f962e03b45ef430d85c20b6a179c6db0e390b6e2c881b4854f184c37b400f801e271214fc00f08fd09060078994840f003c4cb41fd801e26a20f8c00f1ae507be007872e83cf003c6be41d9801e371204fc00f013d06a60078b76834f003c69141a5801e202a0d1c00f18c50656007840482cb003c37d412f801e2cba084c00f115503de00781d8819b003c18640c7801e2212043c00f010d02d600782a68133003c04c40ad801e1a0203dc00f021101e600790f280eb003c3884073801e19fa029c00f01ed0146007905e808f003c3874045801e3fa201fc00f0c190076007801c805301448514019807e00a200ac1ad040d003e00c800f12e20054476401b8fb2065a00cc89b119900561878073001e255405688bb034a068c466801506b21bfc0f389130cd21d2447488d10ab622ec03981a503461ada00ac073015a22ec466829f1179003e0398805119a006c0228047018e003c0d3801500320f7422a40458d56065200dc01b1176233414c88c0803701d400d81a9117601cc0d2801503460d0c3938053032a011437f90d70aca0d9417c874a80a71c9c1a1856300a501d600d85d50e4e0b6c1a18073034a22ec0d181fb001e0054334807500f6079a03ac8bb06b20d444cd401b80360d1405a8075008e0d7c03c893913fa27844d189bd073a17341e483e51ec23fba03cc01b016a01d4023820903520d7c1a280e100f2031c47280ff019a0e741f2881510323d7c3d48c7d124e24d408b854f029103364a189f30a9e2c0a03cc8bb00e606940d189b71252266c2e683c9023e398473381eb028901d600a88bb00e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c25689db0dc240a428144f18f8e162439483d90d561aa435384f08a2f1ccc1b089bf125615442ad44f189ca18ac01f872303c2258a272c74d0cca263c01f427182ca1d343328271007d12ae39984ab133a26bc4d5898116e20c6c4d289a11316152c0fd44ab87ea0fdc39487c70bda40dc2e084e509e228144f586ab130e3afc05e84aa89e31ca481b87350e66005c1fc85170a3a27ec4e3899911b62dc437589f10a9613c228ec7290f8e162416990370d521a9c03a88ad007d0b4e1698ba889cb24ac4a2894120fe1b2c5bc41778e661dd40bb83c1078a13944d585ed128113961e083c309ca1aac4ba44e58bda1aac41f41778e661dd43b9817686f742b41ee837f03261c9c00b87330b3e0c6c29d837b03f621c42a485dd0aaa1ec442e88490cd22db4272437b8e66264c4928973132212c4340431b8fd6033c1db87070b0a1a1c33e8da501320e1c37486a900e907ee399801710e203cc3d8884909dd05de399872f02ee07ec28e831b13fe0d3c2a889af0bda1c7218dc0170e66167c0a883f907ea14744ff85510b861c7484a85ed0e2e26bc6108325022e21641bd880306351476399801707f20fd4007871313f626642a888411956250441887ac83f71cbc399801702ba27d44f8885513da07ec33f9095010e1c5c4ee88b10a3a12c44ea41778e6642b40c9837f07ba05dc22889f1126e25f429d89dd0da627520bbc17714091cbe39980170aae1cba145c28b216913d600b85ab0eaa05441fc83f507ee337a272c01707f203cc27a41a9811e03841894017802e06a447544ab9f2e12aa251c21b04321f8a0d4c4a3035215242ab8551122a245c26f89810e7224242728773123913962db87050fd6196a251c1a9094622ac272889a9177278c2a589dc916f15444f148b583fa0f7432486b089cb005c3ec8885032d082e1de84e5029e082c189489b93ea152c44d48ab894606a48668551113727fc27681770eea2812442c5570aa226044f644a3835222142a8889b1276260439384a29137061c0d4855107be42b43b989be912f0f7c85689e2910b05b400b81970aa22604473485f9d7e25e242ac8e70a96238a422c93b0a9624da2f9c9bf0a9626ea277c3f90b3213ba272c03d217e3d544e6420b884a27320d4c8550352005c10584e509da17cc4fb8981138517ce473859d0eaa0fe41fa83f70e4e26043b789c70d5642544dc89791256171405e81530be612aa276c9ff1302272a272c4e513fe05dc2768a0482ef1c9c00b8a0107ea0fdc355909513d6261c41f89450b8a02f42558f9702ed13b600b87751401139600b877311d50dce1fa83f70b8a1282105c3bd0416005c1b984e513ee275c29d885e89cb3ef41de84510b7e1fac0aa85d5081e1094037831309ca3f021b9c3bd08a2082c00b88b5116e13b42cc837313ee22ac4e144ed877a114445a82230dd6005c1fc84ed108a20e44428981112e270c2e2854c910b088c37583f9077a114445a84ed02fa21ac3ec801713ee226c44248b7841622dc4fd868d13ad22de1de84511302103c29d89c6916b27544f689bb115717541a1489b8972239c44bc9811371221668e893a84170ef42df84731f7a088c228820a90bf1dd44fd48558352005c48c89171222215448487730eea247448d86ab0e4e42b447f909506fe23dc29d890d0da712c436948558352260448b454d87ea0fdc25c84a089471dcc84a892a86e7005c1b989ef0b4227621b9c5990b3627520d4c1a902260dcc47b81170bda24121b9c4a30e6606a42a6811306e520c642784c918411d9e00b81968a9b044c41841a98e66128c2a681a90ece20c60c388b88ecf128c399854d03520dce1b983bd0fb2114449b437391e61dcc46741a98a9a24541b989090ee6247447b8775212a06a448d437391ee1d9c1b943798b6e09021b9c5d907ea0fe42e1851f10b2200c5b885ed19c6247448287170eaa0c941b9837906360d4447d47678b3a1d9a302c5d9068515361fa83f90b86147c42c87c302a621040ba83750a9a1674302891512121d9e5b8891c8c0b238c30290cd13951c4625c89b88c0b2dc4479440f877a16fc3b38313007a016c20786271399128e25188b50c0a1c4445c87330ee6061c4674733802e23aa388c945002e28041fc83f5212a1c5c61088591006061c4e58775140a1aac2f68987135e257408b834f0d6f071c03046058c0a16642e183f904461f6437584ed02fa21ac2ef8933097212c44a0868d1261181600b87d9127d128e00b83f907ee054c2e581130ab621643c287c302ea0dd442f859911d5005e00b88cf031a128a28ec3f907ea0fdc2e484a110aa1472251cdc70e2e011435b84a303161c4449d892f0c0a25142a981510b561d5419285c912650c961fc83f506491c4602288f30d6e239c6e387170b961d540a983f907ea0fdc089852710a220342d588b48da70f2c34046b7802e2604467469988da00fa2a6c3f907ea1ada23cc15d031d07ee42089ed0e5e221200bc83103f611e400b85d302b6236223cc1fb002e128c46988d91172056c2e7889711cd07ee47784a311a6237c25b812d119607ec45c83f907ea0fdc1ef8193051a239c38b85c9022e128442a852683f7128c46988df096e0fd41fb85cd1fde022e38887be80a3107c21085f90012102a00bc47911de1534251869911a6014400b879c80a3) (ReplayFast.packedGroup 6 0x83c54a834704662a040ee83dd0d561ab4576876d15d6026415188b103a22b3a119c1fb156e03cc0968aa7068e0b141cd815107820a5410881d107ca2b3c40a8817100e1ebc3aa8cd310e22bb42028ae1124618da107ca1d03f6063c0fd8ab701e6339457681dd15020a543b88aeb025a2a9c1e083df010e11643548665069e074456784cf00e61b620fdc0f304f603cc0228aed1b8e1c5c1e9812d154e16ac0fd8a81041e29ac157818b1a1e28e454a8111079211fa107c1fb15022b6407986ab15d6011457685ab025a2a9c33b820f04ee294c0c58043147217341198c49152908ce079812d154e0f246e3871707a60eac1c982e905861ef41a881111ef9083e079804515da16ac1e9812d154e343c54a8c4914a507ee079812d154e09745298ecb038e0d440fd83f101e6371c0968aa7031628e418481111cd107ee0fd8a5307e62bac14d80f3025a2a9c0e383d3075a097476583c71b8e343c1928233197a38dc1078bc687e70f4c07981fb025a2a9c1e3804515da16ac6e38717056a062c6878a390b262a520fdc1fb14d50c96079804515da0ea42d581510eaa0f4c0968aa71a1e12aa0fdc1fb07ed09ee0c68a1c8467038407580ed152a2b841b1870d1a3e0fca0fdc18b01e72ba40fd8aed04f628740798233156e1dd4575800f063614745be8ae1152a2624553423387a607ec57680f304f61a54529890f04662a0410b8191165a425437280cc84672ba40fd8aed01e61a5456c85c5017e2b3c13d823315d612fc5b88ae10382287412e835b147242541928a950aae20f21adc0bd1d7e3e5c6f24233810e0642079c27b143a07ec5768ae914d60e940798ab70eea2bac007831b0a3a2b8454a8aa710e20f041a387af102e0f9414a842681e707ec576827b143a2ba40798aeb15b2294c68a82a1159e16ec3f58233152903ce0fd8aed07621144570827b143a0e94635831b0a3a2b3c54a8aa714a6091c07982c5035a0d24433427b83f62bb457487d9077a16fc51c85c704f629ac2a380bf15d62b3c2cd84bf08a2079c5708ad90d5e155c6808a8084f707ec57687d914722ba413d8ab7078a1dd41cc8aeb0aba147454a8aa7068e1aac56c835b1501109e3558a8084f707ec5768ad90fb228e47de82230c4a1be42138aeb052e033454041fb95d216743b9876f156e2bac1e98427143a07ec53583ad056a09ec529895f03220fcc3ac8aa70d5642541a283630e761cfc1958a81152a071c1628ed91de607fc4b641fb95d21dcc55b876f15d6109c50e83a902a216743aa81fb159e11542f686ab010e2a9c5408689078e084423b84ab952a0b1440387ad04cd11de3558a810bda3b2c553808706c61c2c529835110dd11565748773156e1dbc575842703210fde51c8ad907ee294a213cad9075e061c51c8a530d562a0406480bd07ee29ac15a895f154e04a4765860887f32d947f743f784220a4c13743f5801a139a1bdc3bb19ca3d2c2288a950dd62b841aa885a86e715a40ad436d86c6204a192c647216a033a174c12d1fde2a9a119c3b107422dc483f876315c219cc52986eb01e621c40d687b30f621f7c3fa82e904650b4e15a895e84f70ad41d68791068a05741b083630322294c3558ecb154e2a5484a808715020b1439f868b038e25b476b81ff1de107ee33d827b15b107763b886ab15d5018e3268062834b17541bf838521c207f20bbc62b080d058e3438cc6811716dc023875e809b1c34419401782ee022c00b8981215a0c941df83dd06da25e434089b8802f239c0bb808b0e661dbc0ee801711e62dc442a401783ba1ccc00b84bf097227ac5b889d313ba16ec0fd87eb1325005e0ee81a502c6005c399859f07f20fd402685df0e2e21a46718839109e16242c1854d0a3e109c4f5810b133e0b4c83f88db06c201a419f41dd8ece06960b180170e66167c1fb90950e2e07744df89cb06da01342f985b7114e06943808673136a259c67e847686db1c4439941dda12a1c5c0b181dd06da23ca026c0170e66167c1fc83f5009a30821b6c0170e66167c1fc83f50c0a2dc44428c210f0a21b42ef84bf11b1077600b87330b3e13b43028b71110a275c4f684bf01da177c0ee84ee82c7058c39943259302064c495408b82ee1ccc04581638b86171c2e288971256260449d408b8116058c1858177064a0db41b983750eaa05dc288898109da003c1bd89ba86e705dc0b1808b06160c941b687550e66109c4738373125625145b8831b108a24dc0fd892486e71ccc2ff82f50bba1efc3c38372884f1ccc4dc89e3126627ac2ff8b7111750db600b87330b3e05441fc83f70b021f0c1b68981215a24ac4dc83dd10bd0db600b81510e66167c1fb83f90b021f0c47382f511710c960c990950d56021c3928ecb0c42018c1b688e7002e0544399859f08aa20ec84a8717064a17741b988b686db17d42f883f50eaa1de4457887b19f218bc32b8cc303da32c2031c4271f1a018c041408b82c605dc00b87330b3e05441fc83f507ee271c4c089fb0b86022c38b811709ea149c502885116e21ebc40689f106da1caa045c73302ee271c4c089fb0b86058c1fa83f7212a25042ff82f513ce1774045416382ee005c399859f02a20fe41fb84ab0eaa1d5c1d488cb0f8e17b439a85c1101e160422a87ad0f8620ec4288163011e145c27889c71282279c75f83730962)) (q (ReplayFast.packedGroup 6 0x9c42b7833c918b0d4446248e3822e0462142c1510509237e3788b6691bb045c23f48db8aa2170c6888a9a81a70d2c06944e18e1a138246cc34f00c122b614e8af28f371aac2f688ac8d631be43cd40898112087c20c80828c97030c358864b093d234e50d824714d1234608b8113145922fe354807889df045c2774593878e164a437c3b30e0e033c34a86851b49164626d8590900f409c4a981068b270d442c9466181de21ba2ffc86b117e201a19ec751067a0cec33081e08b8b17142ff485590aa300a467c2670cbe2f8a45cc8b91615233650c8a911546312452744ef869613ba407c4d9101d232e1cc839714b9231e505826714b9138e2718ba891873f2c4af48c1940e025c51348bd8b8e22f245fc86910d63d7c3d78fef04ce091c5cf48078f5e201a433c8691ebe3fbc5554235854208d2403c267048e2cca3efc1110792219a3d9c2c31ef909ae1e381c704d51cb65c38c148d8b091c04b823684730e9c33d8755048e025c3d687b30d8a201c3ef82388acb159439648bd8aae33fa45dc3510d6d081e2df82069173099c5d1472d8e5a0d8469744418d16110245bc64b03c122b65878247172d22ae510824714dd21064208a0c914328641238a6686530ca450646098eea18223c0c75516611846258861089ef0e843c043cd879a13da44dc3330069225e3158d6c910b0d1c674486f8aa23312436c5cb1a0d219e0758cb890bf240422845618d521a9c2b0485d8fb2066242dc34f03a121563b78c00908b03b45ec401b80360662420c24714b520fe55884b1156520f622d870b007d0436003810d194920ce440902490630ad41d683d118a504862ab812083af075c000481398c22dc462641cf9f52073c12946118b8a346a0ebcc9303ad07f61e981fc83af3b440f68f0e82cf059c450409f855e18440eb809e821b19cc086405d806601dc02c805d1c011cbe2458254866726043974201800208046c881eb1db908061008cd884a31dbc5e841e984a207a419947e3806631fa29ed0a90a791e566128c23028605046a246038c0619aa0acc1591f3d015e02b879484a307a46bd403b875a085c15786e104a200ec12bc2570c5209423cdc6a9007d1e0e3c583e48f030b140758b4c8ac305942b0477f84662aca04ec469017a0272399c7330ecf2aec3b78abc8e671dd43b98af28e5f176c38ec193032d02a61d980a88e231c2c33287528d230f041e18a74897712ec0e38c3a89772a7c25d8aa08c831934320846480cf137c29e806720c115862b087270e9619a434846e987820f0c5e546d3951a12d454846918ac2137c2ea87270e723dcc29e468181a209522dbcb9b0b0100762db80a3003919fe0248a1b01d62a4a33ec0d11eaa0962317c62f097212c4569462f95ba12fc565460b8b8e171451a4581842e182a1a9c3530b0229121a9c353069a2a22248c167092118263b98c168bff171c5ad45fd85aa180c84d45f7959a12c456b45f58b0a40e2248c1bb070612422dbc5b7003917ce03f806a85f31d2c17c87508be30d943a745b7a0360232158c217056209422c9c1c7062d16061a38a468ab7004c00481068aab0aec5bc43bb877611422a6c0751159151e34a80988a771a5427a90948a4f088c37c87030199145e34a890b019913d638f80cc89e30ef42ae8451020d13be077814889db21d404c44778bfa3e2222ac45508ed13360e3826c87eb01fc3c7419d87ea103200bc017033912ae00b878288ef005c2fb4455802e1e02213c0170efd0c66268831881e70ad407943f78ada1e6a169c3ad05a50fce1e3834b058a36f21bdc5a30de21d721b9c2b50f210db626887ca86b703b465c43258b5e132c18cc56d1f7d09ee1628c2c841f0abc1b641fb86a230e20eec2b51a1d06a62e68c1a8243044461f40f38d22133201ac0f3025a2a9c0fd8ab7078200d40ee8a8103520a44107827b15da0e745298ad9069a0f9440a8f5f1d7e0482107c1a903ba07ec15b41a9806a03cc09080f303ba2a040d48a6b03f62adc13d8aed15b21d540968aa7041e2a541a382c5072e0f040a98ebf1ebe20541f2811105d31eec3de877b0ffa2da213dc1dd150203cc01a85b30e022c2405f8a3915d62b3c56c82338b9a0d6a0eec03503f62adc07981dd07ba1a0c57641a983f62adc079812d154e083c54a8347058a0e5c01a83c1052a0f9440b87dd0fe606a4576875516c6054c09041a9872e088c7de86eb0ce60b9c0d490a0841f00d40fd8ab70aba2bb40ee8a81041e0a64529420f806a03cc0968aa703f62adc2ae8aed031228e4088812903ba2a045298ecb17f100d60fd8ab7041e09ec5408233152a00d41488a1d073603cc0968aa707823394576877115d6294c1a683e5102e1ebc0c08ae10b5a15a43688fbe84f703cc0ee83dd15da097e1dd81d8846707ec55b80f3025a2a9c1a382c5041e28741cd815107820dec0758aed0dae1d542d587ad0f2e1fe4403825f0632063a01ac20f03f62adc0798ce515da1dc45758035010e08ca01ac3b30cca1c2c0dd868b04aa228436c803509164092107c1fb156e28741cd80f3025a2a9c1e085d114d6083c148827b152a0d1c0e883e5159e205c3d7887115c20dcc57582bd0ee20f743568aed0eda22c404c427b94d6083c0fd8ab701e6339457681dd056d08ce0fd818e841f2874079812d154e07ec55b83c10ba2) (ReplayFast.packedGroup 6 0xc140ac81030016002409590730105027e2a885c3013e1ebc435862f0bbd11561f6904b01a6021a20cc3c90fa50fb604483ed0ede2b521f6c08915a60fb41e9904b0bda425438b8333006a022435581dd1542045c5328a7b149a105e45d826b8ffe09aa1f6d04b01120ccc01a85510bda2c945508117142e0c3454743d586ae036a1e6cbf10ede2fca186c34b01b50a1e5c6876f171509461288bce81b7036c133421f8ae61e320fdc61b0619075608b8113169101f61ae872912be01f4338864a81630ebc1b088630161058e20a841708a9027e46788b8811302241f0809f043e058c3ec8732813f02240ea809f0fb2439204fc1d50112166c199851d06361aac00780350b861544142809f212a021c38b86650d0e0a1c0fd85df095a12c436c8b19163e0a442b341fb90d221ac43987f90f5e1e2c1e683d5161a07ec58943d586aa02e440e879a879b2c1440e8b06850f166c14384ad09621b6437482910f2e2e9442d8bd4850f177c688886b0f5e319c3be8b1a813f166c04f8287096211d457e42878aa2170c43685df15f22bec57b887307860a541aa83970f05027e2a885c30b3617fc2ef84b1050e091c3d687b11ebe1ea463e8b4b167e045c04f4287974a2cdc67d8b98850b1a9c5be86950d61087e681808883ab02243b9833302c6143484a87170ee617b40ea41fb869e02e20eac087006a166c2e185510bbe21a4427883915be11a42508aad0826045c56481b908022b9a0b1d0e5011102e61cc83c311e9027e1aa8c0a8113027c0b187d9011202e4399416384f202e604f81870666027c05c90950e2e17641bc80890b3604bc0b184bf0bda075444d85c30aa2177c434886b109e1ebc46988e31421075625f83790b3600d42e185510bbe21ac3d7817d0b22234a0b1c3330112027c05c812f212a1c5c2ec83790bda00d42e18ae511562aac3d68117109e06e2097d0950c8e17641d883d102ae17b443785470a7642d410d84fd198e07545de410794ae2a145558351038e1af205cc09f030e027c19980b9097e1dbc08380351446166c2e185510bbe21ac3d7824714e1041e3b784bf212a1c5c2cd80350bda170c2a885df10d21fe45118aad14b2236c08b8351041e1adc54340b98112166c19980b90d4200d42e18551020e02cc4558ccf14422bcc5378cf10f5a1ec404b87551bfa2124142856b15c9041e2a885c30b36177c43587af115502e6044862f0666027c01a85510b86425438b80890b36177c43487f90bda2aac08b8a2114ae34441a88a990d6e083c542409f8112412c04f80bb066618bc7de82230c4a02e485c80350aa2166c2df82410b82177c43487f904463ef4342855d0776242c293854700d2041c516811711d1041e2ae8b7906c2412419f83131a62409a05cc3330b3618bc7de82230c4a42e401a85bf02260f4c7de82230c4a0ef405c8107025e15741dd890b16f20d840349049067e0c4c6988806817305541ea8580813f022482580bb013e02e43b78a3e817328f404fc59b0666176c2e38163097e1dbc01a85510226177c61f886907960f247af809f155a0ebc0aa895f0e520d8426a8a8700fa09f41e6833f1a623dbc0de820114b1027e55681730172027c54341638bb6376c1998163006a044c2a885c7075e05542cd85db0bbe30fc43383cb12be1ca41b084d5150a01f413e83cd067e34c47b781bd0402295a0b1c59b066600d431781130aa2171c2ef8c3f10d20f2c1e48f5f155605cc05c809f1509049e30c88b705b1036e0758286815b176c00d4089824e022484a87170d4e17640ab859b0666176c2f68035107e170c2a885df033221a441c884f1566184405c80830216106408c852108e213642ca85b91569022635486a7066617b405683b1011200fc069c70302c5022635386ab212a0f7c0ab86dd0dca2df40448392815b17b444d8187212a1a9c35583df0132199405681dd1a1e0d8c14886d11d9615442e190950e2e166c06985df10d221ac2618839109e1ebc05c88411142020c234810b0942046420988d309c22a7c0fd8a4a81a712c42868a7d14ce28641d4867b04221b12056c3330bda02b484a86a70132226c2a885c3030e1aac1ef81570b3620cc041810b0832036c10f839307da231c2ef84b101a61432463c5510b861c5c2cd886910d6213c3d781190a4a231c45088d30826091c43a856b142920ce2cd80b90986177c25888cd14cd130e434886b10721ebc30888a0815b425438f81870d521aac1d682b5015a130c041812b1065130e261883291d70eb41b948e78aa23442093c5db032e0ccc01a81270d56176c47588e7067a0d8c0948ecb118b28b451488c51449239e475859b0bb60cf41b181291d96041c2588aa314fa231452741278d5623b48258333006a15442e1859b024e02c447388690ff223a65168a2b145228940f1c2c50b25049e476904b066600d42cd80b1020e12c45488a4f154629f416282f51e46164a083c5510b86177c61f886907963d7c62740b1875e0f4c394836105a623a481b86a70d52078c1388d31024e041c058816a91db0ccc01a88eb8226045c0858a2d11d30f4c39487c706c21a9c3548589067e1c8c272862b2021239e6ee85de81a7286454880d315450f660b283d891cb045c0898b4488eb2c7c58c88bd164d0f662b5874a867b0b2c1ec872908ea0d7c35586a70d52))) (q (q (ReplayFast.packedGroup 6 0x3d6765851102520d8c5168117118901ce1e98d0f08b20d8c35386a90d9e114c01f404187a61164392807306c6125c236809904c21c4200ec3750a2204a41fe81bd0bb6064405383cb02361ef43c287a902260f4c68785510b86059c22680ab1d96038407a814700da032400e806b0822149428f87170ae6338c61f8041095a140a0b3c3d302cd0e366898d5a86eb0ff41b9ca3f0ede28f2131c3ab01f2098a17ec2b503ba0e2417e8190867b0cf401a43438b8e3afc25a87b8867b2604083433784220a4c81541218b320482197c0bd15bd0bbe22d87270d521a9c41e803f0cca1d2a16ccebf0f761ebc68c87c485ab02f456e42bb817a11d215bc29715ad0aae51e84b914690a2e24c889e84c70b643e3861900fa163419741e983d229ca0fcc4db0226155c2cc85c702a612e42ef8c3f10d221ac1ba8f5f109e20342a3817283ef31ac05841e9820e00dc0f48a2903ee16741b183ab0bb6260407c879102523b2c01a8551022629d435988f907921ef461f87a914fa290c25a8351210e39a40a5866903f239f20fbc1e90ede2a120f4c3fd150d075e0a0813b1971041e01b80ba81f31cd419e4037820e061c0ac81070bb20d0c07c8037150a1dbc543416786c61e6207cc037020e29cc0c385db02b2021c418868901f1041e01b826314ed02a60448be4813f1b9c16a4037806e098c2ec80a9013e226c54581590aa20eb405f8a9b0ede425454c87c706e60ad40798a450c9e01fc54487410e7e317c1db40cf97ce104c5f040a98bb20f7c01b8263212a42b43e38717013e2a2c5078035151205642e183431536075c3b78a931532100c043409f830e2a2a01bc167030e027c2ec8ce303ee20c4061866f0bf61c941ef8157064e0e340c38d0f066e033c3e38ecb06c62604054828b0bb600d438b81570aa2041c38685b5006e0c1428081e914ae1dbc52c4107838215442e181070ff620043d7884b0bbe0aac3b7853a85572bcc510818115c9041e083876f155a296408b88ba820f041c5558a57021622ea145c88f1b7d07de0c3809f0bb6176467183df1a1e0cdc07c82ba83af045c0dc88510f5e060432f8a7081f30f7c68789810bb2338c3928feb06c6061c1d580870e221a9c36881a30ade03e40fb8c7920e20bba0b3c26302ce0a2c39941678bda2a740c9909500c617b476580870e1619942ed8199006a0aac0eb81bb0d16059c22041d78c1e1acc5b58ab31492071c76c8ecf1daa1054209865510f622bc3bc87591dae1a2431486c9107e075a155d0950bda3b2c043870b0cca176c0cc8193006a1b2c15b81bb055612443a08551098e30ac52444c7910636fa248c70b0922131a2a3c49d113d0ede0e38ed285170edc1ef870710de1d843eb828a811b086404645458fb2056229dc4b915bd0f663b98bea84c71dd42f6877304c62bcc54c83b70e0e088c3eb815884c7098c1ec83e10bb62a1c556834f0326425401a81990e2e154408b853b0f4a20540a480b901c21134538453b8ff21adc52c43fd8e0e1fac11185bb02b1098e1ec83e10bb6253a130c3fd0add05c60a9811105d205c413182612061145e7658e688a1b18747bf44fd878a34820bcc3cb02f11366394874d0d4e1aa40b244d5a16a17e47bf44cd83f2384223bc47709cd083616281c705ea047c37e41f79f8a100c34c41f5899a07d40fb820d1afd07d677881f51b6913367908d9703f23b8a261cda7188a10c46cc44bf807a102a25dc44918fd12c628584630e29127e31286070d45035606a90128733191c01f429f8b0e163414f4101801204020b4cc4302d10b8e1d286c4844b1c5c46e40478d52011a0e4c0eb0292072406d421f89be15120e4c21f0f4905862b9851e82bf0f041cc83e5102e054407582c50fe61ebc0b0815f05c60b9c2bb822f044a07220d4c5cb035104261ee88b10d5e04241c080cd0df23f6205ac54f19cd022e40a857d183901d623483cc808f1a9c04580470d0e02d403a4475896619d42d385cd1bca20ec4178f3c862f12cc79e41f18a8617d40f8876485bf02f46f2421587ba145c2c1876d0d5a151a072c3a90de221c445487a6802f0ea43aa82c501ca1bb416f86ef0ef60c5c10a801688ab0a8c0e840b5816a414a1f6c5c910450f362e4908a83b30edc0ec4239842208e21e1c7a31d7d0e0e332868b0db10d361e18299069a0f92118c0970462091a143c5a90cf2025c123880915fd05a60b4825884a316c4380818e8403188c18341bd87b205640448333037a0f341c1818707da23e47af88690b8e00d431785511026177a0dec08907b20e0c0ac818707da0ebc19985db06c2257c39485c5006a1354317855102261154128827d0dc20cfc6988f6f050e127c0de820088ab0f2c61f85750b3a1cb21f6cb5f0ede2d821ecc3d9016202b21ecc0b101122ac43b98ad4816302240ac8187066600d41e980b107b214ac6878291011228cc1f6808905ea1efc3f28acb149a29ec05e84cc87db022455043d990262a3c0ea85c5154228cc1a582c50aa20f2417a83f9117a30fc3de87170ffa1aac18b86a90d4e0fb433483d90bed0fb625d8a7a8163176c199833d02b20ccc0c380b08707182442a4159813e09e2081c34f053221f445d409f8112285c1f6904b0bb209042cb837908aa0ec41e98089066617b444d812f1fd6027c38380cf06c6343c03d86290706) (ReplayFast.packedGroup 6 0x5860b3876f130200d402982d70bb6412c0b9852715be05bc51f8a7114b2044c2a881bd03f206b4573817d155a0f2417a87bd0f0a05841fd8ac882fb0d8439480c70e9e08842b5889882e7412c0b3876f130200d4029817316e2088c375855502fa28dc155866082fb05f453481f914cd05f62e1817d0a9607e467f8aa282fb0adc53f4173947e29c4543829715bd059e4c080350b86014c51e816714ae412c04481130aa20d5c569844d0156038401d87d307962a120b3c17300a629bc51e8981006a0b5c0be83af0a4e2bcc52b81130aa216740d68357034e2aac1e488bd187e059c57241a793020d84394895f04fa14340d3833f044234c47b78eb10f1e1d6430f8eb283470b74555417d80a628840e08a3d130200d4089855107aa295a0b9c05314de2a141088a3d07960e7c4c080350bb605cc08d87bb02fa068c5b8822315ca1bac68241a3930200d451e83cb02361efc3f287bb02a60f4c579875502421dec55583610e52230c148836e82e7014c5428a3d130200d40e08cfb144104860a9823681a718142a2405382e6014c04380d3024102be1298255043200e424580ae824305cc4c0803500a61aac2f68ecb010e42540c381a3056a23ac34581b310ee1cec09084ad0376288c5088a090aa2071c6668eec8377170c47341a382e6260401a80530d5617b484a8717030e02c409081a3141628441358a088347014c2a885c302e617647f585ed0d4e42543238d1105ba068c0dd426b84d60fca029c17303ee014a118c211048e08c43d681ad1ebe3afc527405380a61aa40b985db0d560d8439486a704e2230c1f781e10379014e35585db00a60642090ca7505ba2832029c1730192260401a86a902523b2c029827905ca0a4c5438c4f14ea04843de83c9023e02c42a88a7f0f0a05841fd8a788527054c1e58ebf017a1f041498a41148e29641cf8211058a1d541be429385ae0c3452f8113035a08847044279947e28b45148a25144e0e8c0e38117191e0a4a029c129019200d415082e5066609e452380b1117a014c5284333806a2a1c53a81210162014c53f4279806a3afc18687bb155a05f4058827900a62a92172ca7d15460c3452742a1825203242ed8a2d1452289405881170aa2071c07980530ade39aa046c36112be1b3c26c4053811a03cc2268053083e17ca0f0c3d30d5226043e383610e52257c35386cf0b1213943a882a10ade078439881a282e702b405d81930d56021c2f69095006a0b6c33287170b8605cc5598abd14ee2a742a8859d078e0b141a5811716220b944008ab510961eac2ef814b095a12d40368c6d155d05ce3b9839702e61a445438117020629620f8c397104105ce55687731539028e856838701460dfc39381f10bea1c0c3b1410787521d54089815109b603b43958cb90f5a3d7c42783cd020e05ca054c01d06660424054433387b22f6a172c85702310b762cf82dc85270a4c0d682110eaa0f1c16283490fb61d6417242dd8aa20b7216fc381190d05e616f8f9702f10c361a4820d8796083217ec84505d303ac0778b2084c70bd408f8153072e0f9c1a382c504c50b7608b830c85b7018c84a42a1a11e1c8c315871482c3170c25a841302c230fa0d9c383010d003e00781b282d30c8c0b4407d875601f2118c3a504610a7e2e68b8681f304b407c428b878e0cda13cc5a311bd06a61c2829e81bf171c0d440a38e42138a04fc0df013d0236051808c811311cc0444263878e0ba20fdc61b05b500ae01581fa849f098c619822b049d098e76385e51e25098604b8a5e846f0b143d182f4843b21d404341bb954612d454f41b3865a19b4453416f8a762bca0b3c62f07f6378a083c16f093a147a020c27d0c31007602083fd037a00742ed8107032d048626d81130b8e054c47c81210f761ef46e487850515041e0dd801d07fa0dcc4c080350aa2044c0b3859d0ede041c0d983fb15560f246f18c3e820f059c3b783fd130200d400e83730bb608743b7859d022615442e38153079223e461f87bb0f7a1e145728add09b6041c44f416787fa059c579421d84c62aaa0b3c3fd037626041b1801d0bb608dc07f81b307f604a410e807f02cd08de1fe8981006a00741b985db04c614ec11b8bf503f22fda11bc12115cd08762608ac883770074825417f874a08dc64440cd87ba033413b844482430f240904147854a0a84530401d828e0b5c00e81bb041e176c19982dd02fd06ee16b801d028e0f6c43781bc82ff0f6c0ab8217076611142ec844f01f61a5c0dd84e7090e09620a3c1470e2606f40a382d7003a0f6c22c84030199051e0a3826102b1051e0bf82d7003a051c0c38826828f176c0cc82d7003a176c1b1821d0bb2338c7f586ad0d5e026431081470ea6068c2b7421d85ae00741ed90ac82ff08740bf82618aba06f210ec2d7003a0f6c68788650d561cca0bfc2d7003a0f6c687827882cf135c6ef41478e16033208ec42f1e5d041e24c8dc881ef16142c740f5843a03da050c743060901ae0ab817e80830b5c355801d820e00742ed8262803b041c01b81e9067a144409483fd037a0d8c2a885c30bb6007417e80c91d960644039871701ea0f2c089811b0daa04743de85730f521e1461f8525095a1044020870d01fe08ec182404180e60ff40de80a70b7a0d8c2ed804101420e3c298806b00da052c552835114a1)) (q (ReplayFast.packedGroup 6 0x2f0c08985a507aa2dca07fca0b01fe2f0c0b58bc517da08d20b5c8710f5a0e840b58111046b04b45d5416b9ebe04b485b8bab173a0b141a58fef0afa210a07fc2d701fe2f1426f85cf0b5a1c9c85687390de619241c5865b21c2059207fc5ad141603ac2e5812d1f7e2eac1e48957196e154c2d48bb909962efa043d0950e3e191c2a68086811704440ac808b110903361aa80ef1605010605883f1048206fc0b58043008208841a880cd043103d614381bc819b0f3c1d582cb01ea0c02020c3ef037e01040f082b303f20abc0ef80cd02d60fc412081ad1d62010c1e780ff0f263aba07fc6a10d7e000424684830a1a09dc3b485950e52037e04f8392819b0abc0ef81bf0082078415981f90212149c0fb82350381010602083f104820eac18281bf02d6010c38580cc80830fc41e783ab037e05ac021824101be064485680410bb209f414180cd030a1884283878e81bf0f3c070818701fe079c0f490ad008200d400e80df0432153c20c416b855e077c15981f90ce605ac33b80f307623f8a120c2af047508b61168e311cfe04f46af422d845a39240988d96845b04dc0998d50844307841ab81be841b17a4103c207071a050c0a08d42840f355473d813f1c5505ae678822d03ee077c33c81f8802b061c0f3821903c200540798b7103d216fc12082070b8200d42a78cfe802b005410c81e1069606fc4c08035030e079c355820d016105260f581be802b07e41d7818703ce08640f0827303d216e41a5811107461d5c3aa83c9037a26042e68035025209e43f8882d11460524070816b011e3fbc09087bb002a08841358677089a077a00ac1e10b4e1d6c0fb844d03be09a400a42218b720ebc070816b011e1d5c3ae8aff05c207dc2268221205239920a4c981006a09e43d2818703ce173413981e9069604440a981491fde0fe42a985130f8606ec3c083fb03ed09e60c381e70b9a3072139c34b07460b142d180ef0de20b9c3fb8835218e09c64c0803484d707e4079867503ed09561d682b50a71092e31086270db108de22e8ffa8463172c089835a803b007422f4219803a2aa20fcc01d15dd07de00e8ad083e300743bb41e9803a2b8a0f3c01d1475078600e8a9683bf007453641c1803a287a0dfc01d14a906f600e8ada8377007456241b38e2e049a0d1c3a90746283a0bcc53f1d4a15020b7c5cd02f1014e33381670cd2014c84a87370c62411c0c5816f0cd204b4333816700a6425439f818b057e1cdc31890470cc6077c0d1817d034e3b3478081c7155a1d6477f41a798520d4454e41a38cd2199c0b38053212a062c39b8631208e295c52c8771149105be54381a71509014e029812d0cc6199c0b381df064a19a40b74173873a0a641ac827282df059c09681a302de05cc52b8a4f046628920b9c12d036628fc51e8a2d038e1dc40b98a2e836704b40b780c90366071c0b982bf02fa386c06980bd15661dc456e41b3955a2aac15d8aa28347059c5218a87150a068c0d3c77114ed068e0b38a8714f62a1433a8a29025a29d46e3898105021cfc01a811f06120d4473f417d85360a6455d4173825a371c4c0873f02e600d20b7c0c9149a2a845698acb1466071c14d80bd1c3609b415f87e713021f04221803480a704b4331866702ce077c19286690ada33940b080450c6e05bc15c80b3037e11845b5805311960d4c34883e5102a205c7af87af18ae05f445981a31d7e0ca453d41a391422b2a0beca45141229345208231148505ce184811706a2145a0b7c16115e9059e27a812682c316c40f3412787ba0a3205dc01d017602b200ac01d0fe61f7454b8a6d002a295205dc0bb15e104664568a8681e7007457840bb803a1dc457740b1803a2a0a056c01d157102a600e8ae3156a01145734089983e28ba039c2a314d100ee4728034802f0f1c00b4037a14e21fa00ec01d015a1dd4058808900e600ec5a080a9006d02b600e80bb011201cc01d8b3d015a00da05dc0b100e61d9a058c08900760464058831b145502c605887730232022401d801d168502c60398119011200ec00e8b3c811305b405d8073803a03cc039803b145602c401b8109011103ce01d80f300e62a645b88a93130200d40fc8a9081e701cc058c03b15321dbc54d4073803a07dc039408980760224547407380e6046401d8a91153628ac52e80b10b3a1aac44d80f303d215441a18a8c80e705841d781190076176c3058a9b145602242ce8981151e00d409385511ebe21a42ef86d30d560fec0f481e100e50586825811980761aac01b4073824e1ef43c287bf0fca17742e183d3007605840398d0f0e2e0a440b3811f023214945288ad709360a2a0b3c7c5154505865488a45151202f4145412780760bd40938a89154614ac75f81e8824f00ec35581e9024e3afc5484159868e07c2069c32f150d02b6293810902b1014e5598a6114262ac41438aba8077014c01d80ac80a700ec0298732807700ec069803b0bda061c4c08053006a05843b78a2305ba2ab20b0c1a3144101a635680c709da1d3a01dd04b02c2059c3b78981006a014c01d8b710a4e16fc1118fbd017e079c48586eb0c5e1c94034816f02e6198451b417385ca07e453f8aa5061a29420b7c98107a62de41b0833b04960cfc16883131a6213c201dc5c3147e29641ab81130aa206f422680ab01c200ec3e983cb150d) (ReplayFast.packedGroup 6 0xc4c06c855b09ce04940514173819602963b88ac880d71dc45ac400f942a16c4022863719ca064412e817303820294267818f1ed20af40c9800f065a3b0c01a830f020a19b43378dc300d6411a052c173025a2a7c1e38ce5069e071c052829d02be1e5c2d48bb2838f2e844708bdc814b16c40968a9f014a411c3b1837f051a42b43648717182229bc14a8566814b1bac3828235014a16a460441c1808a09420b9c0450b6207045d68f15017e1c045ff817317f507060968a9f008a33945eb82c5078e16c4108878909ee1bac823876307020dfc7ec828d0d921c945ff827903b62fea0c8c63714f21aac0a4c10909a5021e2d88086825f11a414f410b8816342420440f583de4252032c0650fd9005600a802c81630954020402d83321e8407a8191038200b40f0820f01620d8c1e882190bb221bc4c08ecb19c603cc01a81bf0e2e0ea408b8351038e02d445d8e6903d21fec28387af0c8a1b5c09f80711dbe15ac0dd402d81ea064401687a104320704085812f01e5042e075834b058a16ac43f896d0f5a1fe44c08035022e1a6c264814900c100b63d0821901ea06440e086b3003616ac0cc83d103ba07840df8221058a21fc4b6888b0f5a00b40f487f9016230b40f187170216045c2eb803481eb06442f682ab0382077c0c8821901ea078415780cb037a0a1c0fb860503f203ca157c2ab01960644056877110ba03ca07ac21901ea05fe1df83c1078e02b40208d0e81eb0aac06581c103be0e940c8815702a20f7c07a81f710ca03cc3aa85ab0ee219dc05683ab1a1e0a44020825d042205fc04784d5065a11b433885b5072607a416187b5030103d615580cb03be03d40e041f98b5607e2155c1df03221aac2ec83df032617b4058876d006a086438b8117082e06fa150c87111520dea12ac2970379086e0568219073a0d3c1e0819707ca20543fc81930d5600d40589095022e1c5c0d5c8bb037d00b610b83cf075a0ad40d582530562095436389611ba204343f7802d072617f43f4401b81e6006c07980cb0636086a11ac9d109ed086e0658c6b043207dc00a81e103820b141a580eb074216a45d887b10fea0b9c3758b7d03be07e662481be806f00dc75f411d83f2086c08e82351b3507560898117169506860d081d517dd0a6e065829b16ea2e3214dc6770cea2dba145c28b08150a4e17e82e916290a2e01e8cba81b72a6407580da8287050c7418f19026e366a0a1c1431cee04e46c741438276050c6ab428387722ce213dc0ad01620a640df42798d26112a13bc0ad03c202c410c81bf072e0d34875827a82e705cc5a7427382522d1c103426b96022e3c5c88b8109b61072131cc0d179a02f45ab42418ada1192102c2051a7a38740f58e18840b081469a81ed1a65081610284cc846b086c2168dac843707e408e84370856367208ec43b087204720fcc4c3188a10f42198f2683e7118c0e4c0531049071687088b481ab141406a41a183aa04445ae417384662ff20b8c3910945030e1c482170436030c14640db953203bc59440cb83f2032c51e817115e606840c58abb02e62b942e983df0eda07643ec8717153228842f68aab069e153c08b80da8343032c51e8193006905ce0fc817115e616c40658a3d0ba60de41ef870103b22aec0c48a6f153228841aa81c5155633ac0af40db839215c406d4171819628f40fc817115760e740968193155600d40c48a21069e045c05a8ae50ad207e40b88abb073a032c51e8193006a0624510812d15560d3c08b80b515ca16b42e985eb02e607e40658a3d0ba605c455d83df0eda1c5c0c98035025a2aac08b83c1073a134c52b8103150a10040b3417383f2032c51e85d302e22aec1ef876d0e2e062451085ab032600d40968aab022e0f0423f8a99069e0e742d78325158e154c6738ae50ad21c342f58add05b612242098cdc82e3032c1208a3c819705cc0fc80cb15e61d540b8803503422aec0968aab035e098c38b8127150906860b880350b9605cc0fc8dc70e2e0fe40968aaa82e307e40b88abb04d61cd45558111079205c455d80cb15e605cc0fc85ab08fe1c5c6e34171834205cc1aa83c501962bcc1d18755058a42dc54281710115032e0b68235031e07e41de8273006a173c2b18805095a088c38180cb157605cc096868f15562a1404581f30f9d09ce11a8abb02e603342288ae4846b01140fc41f383f2174405f868515a607bc04e8adc83431cd45554173953207e4096816d155605cc09481f282e7295c0d08abb03f2339457990b7046a2a147af881502e507ce0fc8ce515e6068455d839d02da00d463e81130f761ef441787fd031e3f1c0e28aab069e09cc27e831d0e1a15a40478fbf0916074c2568ad30e9611ec38b875914ae23640f98e9084e707e46728af315ca00d40d08abb078a1b5438b839d069e13f40938a850532295a0d0c16d034109ae0c68a2084d31c3465d41a183f2371c18481a0838b04b40fc41a1848228f41e98269150a0f2c1358aab0e6a0b2c1ae81a1067200d414881c502361efc3f282d504d909ae1208a3d03f2371c38b8111046a1ef43fe88bb14ad09a61e98d0f03f2295c1208a3d1b8e1c5c1e983ab07e209f413b8c5515560f24088823506a232543de87b3072509060c581f8846b3fbc2e68adc82d7310c34040cd8a9e033207fca0b01fe15242b18569178a)))) (q (q (q (ReplayFast.packedGroup 6 0x77604b867b08f9076603f801c83a31b741cc41c982de2aca0e2d095031d070e3b88a22836316b40d8417d949205f453b41bf8852106a007c43f001d06f625b800e837712bc00741af8872003a0d6c553001d06ae21a800e835310cc00741978862003a0c9c42f001d0646216800e830f10ac0074185887a003a0bfc43b001d05ee21b800e82430f24090417582a208e2026c2cb009905ce36781f282d70c8c0b5415f80f23b0a0acc621046d05361c581a88273076400a413799ca0052081c3c7020504061a7815e81fb188425f401380260402051cd310d4901e6393898101fa01e40968563216e04e40a68341064a04dc285846301461c542f8414f81a628fa0a6c139215a0dfc0a7814d08a2103a0a7c0790baa158c09c85b30bd604b44c08190829b01e485b856301fa1c9c0a6800f00a61d2c09b84b0829b01e42ea8563027216cc2f5842909a505160658a8b0ee22a6a09cc1931302063a09bc079215a0e2c85b85d50e4e15842d686f309be118c0e2411d895215ec25240fd81fa0052084d06109be14f207ec7270ac603f417c80530c7e0bbc85b90ec81fb03f42b183250e4e260417790ad070e0dfc1348193023a1d2c0a7818e81fb1c9c4c08563216e0bbc856838706fe0afc1c48ce5021204743a587510e1603f41408f5d0f910476029863f0cd61c2c100410984d242b41c4837f070e158c17790b719ca04b4084830705fe1c2c3a282811d963d743f186ff05363904789813f1b190426856837f070e158c177872701fa0fac0e4875081fb0bdc3a580530c7e3f5207cc559001d036610b83ad079e0e4a058c0d90162081a079ce05026a383206cc20711ae04d409c8d46817712f400740b1826604ec09b8d4c815b3ea406884810fc10296209800e811b25bc129407d8a0e220c0c240718c2e01c46eb82291bf101c6113822b1d7101361af8c8a805b01c4007401d88ca04740074015802a00b400e804d0aba03e405d404d805a005400e83b502aa413407c807c808314942bc8522803b013438b9095032e08640268717212a079c1e4801507a60d8c4c08ce31a1e007409485c1052201040ba81bd02f61efc05e87e51c1a0c44136404d84320054016817f00f200d408b804d030e0f4c0f38d0f0b9605d402087bd0ffa06aa026c04d01e602ec10d86ab04f501e64c0871c809b00b42ae8015802a065c00a80ad03c20d5402680bb0d5617b484a871704ed01363ec802c802b005401683af00f201344af4079805a061c0f381e103d203bc03c80cb011a02941488041044206f475f826f04661eec1b5837703ee1fcc05f82e70de203ca052c015005a0ebc4af408d80f2005401683af03be257c065802d030e02c40f3407983c200b40778015030e079c1d782d30036257c0ef80f3008206fc11083a70de2168c1e581ad05d60a3c3fb80350f5615940a6800e809b00b400a83af011a00b40c381e700820f2c12e8291002a0d8406581bd019202f475f82970b9a08cc4c087bf03be07dc01a84630fca03f4226811304da06fc11081c301c205140f58e14801f003c0268aae80bf136c1f6404d8376062c0dd804500f2017c50a804d10fe2b22026ca8d03760114518804d00be285403c80a503022b0a052c0790376017c50a8c0f0e560d9c6e387170daa2604609404d80be285403c804d01c21b5c3898ac8809b06ec2d6870d06c601342b4879f00fe09ca03cc1bb0f5a3d7c138807905ea04b454f4079831628c2035c96112d1017e02f818d0375017e557800f80d61acc0dd812d153e01e46728a8d001e01ac02f8f8102b220643d481bb0a9215a42b18ac309de00d203cc0a500d5003e051800e80d706ec0968a9f00d628541cd805f179203640c99095006a1c5c08b8a790206292a035c0cb00362b240dd817300f1017e03581bb00be1c3c084406b8d56032c0d783dd00d606ec55f8ac90d0628541438ac0835f1aac092414983a20dc417141098d56042406581bb0ee22b2435585d10fb20522084c3dd03761aac0358b5716a61dc45ac81090d062d441438a1480d707740dd85d10d560f743b6871700d6078c5dc87711776339485b812d174206bc5db41e38d5604940dd83dd04be2b220d7c1af153d01ae0dd8b3516ae097c03541dd83760f6c53186ab0196097c052414982921a7c084818b155e3394082830f0b6204b4007870110ee2a7c1ff80b3069e372a05ac117069e02d20e3c5851139069e4608a32810f069c524401b8eae1acc28e801b010e071c45f818e83b728945288a45019a29220e3c7570d661474022801a83830d445e941999f7a331c823819881b32854518812d153e0e6c5608a791d7e3d7c40a834d149501e6354812d07c216cc03c8fbf0322036456441918e4e0bbc36683650ea103660c486ab025a2a7c1a78035073a03620b9c75702e61aac2b18035025a06241ce8a9f069e03661f08a31189613f202fc05f0ee2062402f86b3025a2a7c06c8563006a045c1a783e102522b242938405017e3e0415e8e6c80bf04b454f80d90ac600d408b834f031204a40c88ac90d06149c202868d00be098c7064191873a03642b18035032228c206cc34101b106460968a9f069e0f8427e8c4b05221aac0b38f690156085c1dc8256824b1dc406540d982e6028e2d98fbf0312055409685d119ca088c8668fbd0df2134c241848f0b2a) (ReplayFast.packedGroup 6 0x1ebc45287fd000e091c0658a5d0cea1e9c3758a450a1e010c45d809f01b20232020c079006a0f24118800f00f200d400a804517da2a6a007c079006a00546e38717008a0f84023818b0062003c0548a3f07921b52007c3d3002a343c02580cb06c6062c1d58079006a371c38b83a9001e28dc47e8351144900c61b185d10e1a1a7c1378053036d003e1d48755022e0b5c0a883c90b960bd41188cb90f761efc3de80e101d2038c3d788a5033e20ac3fe878501821e9c04986eb06060b0c5c4832103ae0d4409e85210082137402a80310c7a12ac0b78829111a06fc15380bb001d011e00a80471466022c5478057156207bc50b85d1008a371c56a8363025a01e41848aa1006a06841e485cb046232e456680e10d3e07e41064057802a04b45508097142e015c065808b151e04dc05e4097808e28cc00a812d01722a82045c10115aa022c02280148117011c5198ab102022b5404b8015025a01e4550803501162e540d98a7a8203011c5198015025a01e455080350b961f7c50b8107031a2ac204bcab106aa0402023c01503162ac400a83df008e032c04b8a6504be02f204bc04701960f7c04b8a8f027202f2083c015142e041c0c48a32820f285c05cc0b915aa0e7403c8035069e13f43b880cb0d5609da05cc0150d060f7453d822101170d3c00a8c7d1ebe205405c8a651e2a032c14e808b020304dc547405780ae011c23c4057808e28cc00a86ab14f6371c38b8acb1d7e1ef408887fd020d011e00a804703162ac2023c221002a062450b839b01a62a8402380b51599011e00a8189142e0404550804715aa062c02b4101a12a1c5c3558a7b022e040442c8803020f22ec526405795620ea40ae8511002a17441f080d3154202d45668771019615a434f86ab1192063c10e909515960b6c0d680570e761cfc05286c919b60952080c0150ba2232411d8aca81a704b400a40bd8ee22b5204bc201142e0a8c00a8101025a2a8204ac33503cd02461ef8138811b283454387df14e500de1308a10800f1aac03c8015000e00dc0c68235006a06b40898ab318fa1ef43d48083029600b45274083869e04b4551403781060f14046846f1d7e046c01b408d802a133c11a84ad0f7e1e1c0468a7b08d208842e680a5094102360b68015019208d405e807910a600d40d680a50bd2388a041c015000e063426784ad14ee04bc558400782da001c0c74037806a1cd453a4007800e00546e38717008a133c0b68235095a01e401a81ad020e0f2c36a8acd025e2b5a003c3d30096343c2568015099e09e42d686c907a6012c02285d102a6001c06980830eaa16ac01b85cd08d204bc0ee8a7314b60eb4475810d068a21fc04687ad101e05c201bc5ab0b5a0f4c02585d1152229f41e5817514ce0eb4475810d068a0252003c4ad002a133c13c85ad0d920f4c02580450ba2001c1d688eb021a0d1401b85a901222a4453e809599f602341158034812316a42e68469025e129c53989df107500de5658a8f14f600dc56a4007895a005426782790b5a1a9c354804b1b8e01142e88023039a0e8404b8acb14f6235456a8a651d7e0a7c1e582110eaa16ac16c8091012a1efc233846b0472001c3c3821f032a0b24163811d006a183c0b140978652025c0978a6684f3285c506812f1431020e56580bd14f5015e02b83e30256020a043cc29010d09de526829914f507061a981c084e7120401e83d718b509c60be82a50195096e31f825a84df15a43a941e18c760782136c6bb019509a62998b8484a712fc1eb80118bf2094c008842284c7353c0c88d4884af095c6d7425d9d063a1c0c98d5a81431d24050425783263cc212ac25504ae065c0d58dae84af367c0c28f3084ab36d47a681a91e6d094e2fd840308e1094659580eb04832fa40768b1c847702940d680408473054c1e141dd8b52091c40481dc846f12041eb423589a20052115c4df02e108a60298240844f06b4110c0790069086e3a980fd0f3d07060e08b7f06962dea0e0c3570381086601c848b204501c60528070841f190c211800918b5081e28a80150de600d2102c2051b0e06a47824205830e06bc6c240b7816e08060c4801483f3115c03f41f78b9e1f820f9c56d00290786014831521890746004840c82e717a400a415b9d121ae474740859b6e3d140c98f3880970ad4159815b03c202145218a7d14b61b4402581d114f5012e00a82b303c2021436886cb02e6371c1e98a4302b60ad403f83ef07e2012a0f0c15b002a0ad415980451b8e29640b9818b00fe03240a781e0810b1b3c04241ef831a00520f0c23b0d860cac10241d1837619ec0f74085802a07cc15a82910316021452087c5144902160ad801500fe0acc0c580c907e20fbc35386d10d96371c1e981f3056a0a4402581e1005a02f432886c30c5a0742025c6a70b5e012c042839304761e3c1988eca83e7056c00a82b302e61b4400a8dc7149e04b40af8ecb154601fc00e802d0e8219120f7c07f005a1b2c6d441e9831600520f0c0151466289c0dd8469042207840c68a0683c319ec2d381e1051207720adc0150ba200541f8815b119201e400a84d10cd215b41fb875109761f8c320415b802a15b40ad410794fe28345148a7d150e168c2e58106810b111c042849683cf1d4c0e8875083c715b41fb836d0cda074469741e1874a41aa0efc5d10029)) (q (ReplayFast.packedGroup 6 0xa015cd9702e636bc00c8255000a05046a880298176009613980fc8033014401580311f2a0094014869d03ea034400c8b83020e3b0a014cf951de2001404f86f5047e3a3c00180290fa23e9c05680eb0a5203a4098848701a2396c6ff8ec90486008430785f9036a108c16b855a815b027c37a8e8f00ee14140988e5a813f3e5477880a9000a3d340d78f43090202b4001809f220a00d428c8e8e813f18ec00280eb0b2a14d4747831500521f54430813105e6396c85f8f5680a30014005c05101d603e4085800b0012108c30085f9080e14240b64031805636d4012c6210c8600c4012840a806302a43108005196a3e8c0758009081a03a40ba8481018100ae002809f021236bc0bd8da9005636ec85f8d51006202a424080ad0006068407585950a6a04d46af40318c5605dc205800b001201443008030805704246d7817b1b52001401580030a6e02b43268b8501f2108c004810a815b02a42408268805704246d7817b1b52194c00286db005602a42408f951afe068428880eb015a165434e85350346357a0d0c035220a14646af402b8ca600147d48d6f112a13a47ca869d0056354402880eb01f104260718ec2813f05fc04f810902e601dc2828e5702621bd47454109805a05fc288852d0a5e000c0b98e8b02623e5472b8ee9217e078436d8f48813f06140bf8f411d8603ac0028f951dda027c07c810b1cb2002c00481310c0202f47d68e8c81f3094c7ee409f81d614440c2817f1e8200b400280a909021654299853500063a340f081310db6396485f8f5280ef108420f85f903a1019e1318d4a8067028c0b9909102d2038c3a18c5b01a234c418282010cfd004603f8033002206840b98059813e368c0bf8f2c806700447a88f3b00fe36e40c981731e8d00462a481ad02120044033803300ee01642a1803480cf019c6d181971b71019e0d481851e7500460d6803500ce01fc07c801080cf04242a48185027e397485f874a802303ac2a48c3d112a038426f80670b2a004441b40f981d6042403f81b301f23e5406b81b91b7230f46c080ad091212046b880030fc207b435a8b928373042403f81b301f200b40c2813f14a2345c11b8e5c836706cc7a381851b5506ce0bd81af1b7104260d98cb50a9203ac084820f036701fc0d98da3030e188432e8daa836706b40d4813f006a394c0888ff880af06ac0c88d4a80ab06b402b404580aa01120d1c6db03c101060d181b3035201020d9cd85032e362a0d8c5090ebd069e046850a83473c446c481ab1e0d06866d98f5103563cd20cfc29d148506567eb8407174e10242fc802500390176075805c831b04440d68034831706f40654189808e032c2598ab2806303ac284401580620052041c08300290606114801482eb07dc00a416f8c1a0052085c10b002905b6145801482d31a7c00a40ff81fe0052061c0c30029059e341801480a7014c00a4163900a00520b0c167002905560b080148297097c00a413986320052097c325002904b62bf8014824f101400a411f9f7e005208ec3410029046e6b480148227371c00a41118de60052086c6370029041e65d80148203330400a40eb8b9e0052074c55f002903962b4801481c7158c00a40e18b5a005206cc5d30029035e2678014818317ac00a40bd8bce005205dc5e3002902e62d98014815716c400a40a98b5e0052051c5e10029027e0c881ab1b55025e1468014812b0054848880b18b5024e6ca81971b1d022e03c80150312034c09480950116024c1dc81550162005409380d70b01025606981ef06c9022e00a83b90ad215b40458cc1089a0c8a045c217002a15b42b483b9011600f4055867c8127034c1dc8155108e16dc046c1270029022e00a85690ada05a2030c6270501015e0528e8280ab08146c481931e0d01166c38f0d030a081465a8f0e808708d43e54041830a3c22011c4db0a9e1072007c0d3002a01042b4818b0b5a008c00780470b5228b403c80311f7e00d45448cfb14ea059c20084d28083008c065800f002a011c02080d3154a2a2407280451559010600a812d026e00540c5800f154a2ab451681810f5a213c6e380790e2e00d446885cb0371008e00a804300460d8c02084c48047010c00d800f02ba19fc02a8023154a2a2455680f90de213cc42687b710fd008e02a8043002a012c0ae82d30316015c7eb86d9000e069c01140578086310c02ac0430096006c00780150ada19a41b6867300aa0d84169849f0ea501565528a8905422ab2021c0150b5a0c6400a818b0036003c0ae804700aa1c2402b8043147e28d4516846903760b4c0ee8a268087005402185690316012c003879d038e025401a8cb5035a044c03f825d014634c40d84057802a1cec6e34055802a010c0c5804b001e011c03f805506c22a245518a2d148e03ac0dd8007005a352c12584be80ab00542b4807f031616b43a988750436402c69884bf0161010e02583630e1a01047d48cd48083012c1b1856d0e22078a007c0470b52003c0208015008a010c03c8035002a371c38b818b1456099c16280eb0696045c3d6896d0d361fe451281eb00c1010e00a818b147d01060078079006a005402280470b520f240208cb7153501060208079006a047c2e583c9001e00546e38717008a174418580470b5205740d18cb7023632e454987bb0f7a03842d685690d3e) (ReplayFast.packedGroup 6 0x3e9c43c8656806708d4005802102e600f402080d7017a00cc00380430d562daa021c1ad006a03640b58e0109be048c0b88087039e0ecc1b28092807b08d406b81b6801708d4003815701ae002a019c1e9000d00ae6968d2b032e002c6944007800e28d411a8027800201e40af80d3006a04a44688054804703a402e4021846a01fa00fc235000219a40ef811d00f21aa409c80d302d2112425d801f0236010c3b5804b1f8e018c03e8180803f11247d7401b85f62b7a00cc3c1039500460758178801b058c000c17300021d0407281f30e92003403f80f700a2004400c80d10d661d1c00d801f032218cc6d08d670c263504013887b00ae22bc01e8f5500061d640f8401f801a006400880f702e6000400d874903e601fc3a0805101c6367402c8032803705cc00081f30e9201fc3a3817f010a05cc00080e503e61d2403f801b003e015c01e8f550056000a00fc1f302e600043a4813100b2008a008c0e503e600043a48173001a01fc3a3874101c601dc068802d00b21acc0088023004200cc01680d1186236846b38d9d01461b6c0cd863303fe361401a8117021e045438d8891112622bc0f88759000610947aa8627188601bc694801f033a109c81f80811a7500860108033813e00d2010c9031acd006607281f3001a01fc00d80e3003200f47aa800300423b0c0b980010e9207cc019802280430194010403382e600043a481f30e82004407180350e8e146c6cc8f2b005a00ae3ac8a58803305cc000874903e6038c072801900ee015a00cc17300021d043a481f301c6039401a805900ee0044011813100310036000812703e6038c761804d1bb207cc0728f55007a3ecc01980e3014600340b981f300021d2401e805701ca03443a387410226019c62080968047008c015400d801a0a0c23b8fba80cf036c06a8771052501366ec80010e9207cc07b81730e8e038c001803501961ad435c80851e4e1d640528ade804304ac05b8128800307cc07280f702e600045d38fd7098a3f7402b80670cfe0804076400183e601fc050817301ee07cc0728001015a3d52000c17303e6028407b802101ea039406880010f1e292402c835500ce42fc04383e9148900ae04a8d56800300040b980a10db209f40698eca804700ac742817f1d0100060f9807f0142000401180f702e607cc0728067007a118c2064023814207cc02c400181ee05cc05081f30042028c07e80e501a203d40718101026e0134056840d10363d541828c750006404c63882cd09f2121c40f80c1006a062c0008183004502b601e80ac818303442a4881b1eaa0c1463a8003202603ec084835904d501360b980a103e6038c07280d10402029c1da80ed006a3d5402680c10005040607b8173014207cc01080e501a203d40718101007a2d540828f550416022c001803500020d540a240018212062c052800114c208bc6f94109980a301c33b8bae820305cc0f980f7014202b602c806681433434072815901da42440f98c5b00720344050873d01ea038c01a818f02020b7c0e080ad11a2355207ec0f5049903de07180e503e601da07ac1f301c6039403b80f703e603940688dd901ea05cc03390bf03de03e608290130756162a07bc73d022503d607181e901a604a2076c0e31a6207cc0728c5b00b1035612082d701de0942011ca0900462942067cd4d1a9e065c6a440c191a2032c35a815a80cf019c02b40218042030478b817f1e3503060d581931e39019e0338ddf026204f40c98e76815b00b40ed409f8a3602566ae81911ab1019e02b80211bbe04cc6ae81911aad009e6ce865710f23e9c75d802700421d1c6d0405780ce015c72781931ca9019606880d51a7e0ed4026405780ce015c0bf8e4c80b3034c07280d10a92038c0958129103608040f480350dea035443b8065060a0fd40e0826b048a0294721405180b23d1c6dc81931e7500ce2428c42806329445248023141100ae0c981ab1d1100a617080ce804336446c781911b29006628d8d988007000c0288019004200a40188c5b0072064c01e8e5101a23f5c0548033092e11b407b802b0a22025469887490459025610080a10cfd01460108019005200c462d803d1cae3ca47eb80a9007200cc24b846d01ee00ac0528ad700a2286405380ef152101460768ad680573f5c0548621005600d2019c003004200640198f2903523d02019c003003206bc12b4031806200840018193035203947a04031800600640108f29035e039412b402b805607f407a818e805718840d280948007006401080291b3e36a40c382572122354407187490e7a00d401980030a36357a014c021003200a46cf8da9032236d2014c02902fe064c79b40299e8606ac7944021803200840b98254804300ac0b980210e7e001405d802500523c7c09e8e588053001405d8025005600640d48030804300ac00c8051017600a472c81d31bfa0084001809f1f523f5c76384e9015a1d147a986db05c200b40fd409f817a3cc400280d70902165404f8111114e00d405280cb15be1dc40898ab2813f027c11040ad827a3c7a04fcc5b001a1884288860309cd01460158019031a0142014c005005101460d48c5b007a00c609f8e50805700646cf817304aa36bc01587450e7e36ec00180310db618e428a80d118b635bc01e861b1aa213ac17086f7110e222438c4031840e))) (q (q (ReplayFast.packedGroup 6 0x11a42d0800100f200d4094854f0b92234464f8c9b009e0bec0778a2a802f00440018a35026e01e454880cd0069004600f84e90006002402380cb0fb20f7c048814b212a012408287170022020c50c805d14cd004600080d304420024059804709b6153c2e48c81190a37340738037039a200c40e4003803e032c3b881df003e004457381690f8e01e4556803507820d3c08b80031446080451f82f50f7a3d7c3fe8815002e046454383e506d2164c52c4017803e077c3e38079040204a401a8117069e0024065808d02c21c5c0058667171200ac1b4829109f9000e0ef83e10f8e2ab403c8035022e0044573815d0736063c84a871714b2040c543804302c210040014011803e077c06580110ee21f1c03c8aad005200d2008c011003e070c0654011805a0024023800101a601e41008aad006a04a451f854f022e327c00d400f840228da004c12f015200e401383e1049a077c0048403046e004400f8001004e003c1f0816100061f2415e87948023077c00f84810012008c01a85090002122c2448403004e0f84007801101963f34012877103ca058456f8a71057a01c2008c1df015205340868489090206c2004c07900fe01dc0ef802707c2000400780090152008400e4009996a005c008801f03be02a43108c5b18d205840ce80090f920af401790db0089004600f81a6801f04bc0af801f001e04bc00080a9007201e406180110062188404d81610c7e142c01f846d03be0344634819d201a0962018c1df01520086012804d00ad0046007812f0022080c0124011825e0082007c1df001e04bc01880030eda004431f838b02ca11b4284400f806204bc001800e806300c438b80bf004e034c03c80c70e1a00f401a4031825e005c018403d803e0f840658771028a04642b38aac806304bc012402d803e0492013c0d3000a00b40978027156500b654e8079006a045c1ef8001025e000c1138201005a42545598a130e2e0154052823b0bde3c646cd8851069604f43d78a8b0dae04dc55e400782a2001a014c39b01690096000803c8047038410f4021803e096a00bc01f0491005605587008027007c15f401180021d3a007c0010ea1001e0788016800b07a40ef807900020014001816f06c60d840f78035001e00a45038a11141e1964089400581a6008403c81df000200440b7804b008207a40648169000e2dc407080d3022621d41e9871f013201ec02980150ce21d4c02380130046032c0a780310cea0fbc00280df21c1008e0ef80e100b2317427f90e08027234401a401182260044020802500021cdc5c2807f00a1004602080250e1a00040f784df0046004400980b0804b01e40ef804100021d3c3a981e902d2034c01a8b85035a01fc0588143014a075464e802480970104021c00100d101060ef800100861d4c020816f00b6077c00080430ea601040b780d3009602c40f4904318fd012e0ef8001008205bc02187e30ea5010e029804183de010c0698041004301e40104041800201fc058403d80061d4a016d1051af23f22001c001005a057c0ec822700fe01840af802d007a000c0208001009a02f405d818f07b63f2400584810b2a037403c8161011a100c81640418002057c016807f07e2002c003848900ce0952001c1ef0172057c016800100fe0134030800700161224240848b04aa02ec7de80670082225c3a58079000501061da80a7063a0b0410b867c807b057c016807f00c201040f78001000e0804005848b007a012c062827505820ee433e40418002057c016807f000e08640318363110201ac020800b091207a40328255049e1aec54c80ff167501ae1f880638002057c016807f04320134030800700161224031806b007a09fc16082ed055100f62448d37007901ae026800707020dfc40f82f1007b12240038065049e00f45204061800e057c016800100fe002c244825500ce0fc4030406784da0102032c4890e5d018615f8041019609c40cf817c805b00b4030873f038900b60308079006a06b403f80010402018c1af820911a2356c0168027149d018e069836480c31cfc089405d8cf20a8c0a4405980b2383c70f81331c0d016607981410276380a028c01d01760384003804d00a2120426940578902014636f862b0b2a14240ce40038002007424080a9009a16542448003006a1b8c0288f2f014a015c3a9862b09f6067202bc73b03323d3c3ac8ade80a3000400e848900061ad4065404d80a201340cb81ab186901466858c37035233da026ccf3030a30c201ec2c1007a0102025c2bf05820ab4045404381a242fc07c403d828e032a01cc001023d00ce2008160805700ac018c0310d761b0474740319ce61ad4738402b800e0182014c1ef001e282200fc01f0002001c014811d032900a6000800701c2047a010c1e90251002e269800781ae08d40db800703d2008411a800b005a00a403c8031006900a60038173043a034c00381e902e60084005806d01ae08d4355815f0da21b240208fa906ca2dac1d980ae80430804003400b800e080436880d7046a06dc0108173001600cc6cd8d89000e055c06b82350d6636b47d486351ad608f430a8029016600aa014cfa91ad6366c6d686350d660a140b5803d12c2374401c8493092a406c7ae862b00d6041c6d88cc9019e00a401a403d9b5a3ea46b58615047a3624015c02b0f9a) (ReplayFast.packedGroup 4 0x1384009831e8023007c00280030012011c065877f145d001e00f8003153a0f1c1d487550012011c2d480cb002228bc47280890b96048465c87bb0f7a084c45287fd000e1e9a008c2252129003e0028003142600140018abd02c218840028003156601e401a800f156a031c0198024801f007c0048047019619d43aa85a902a201d44168316800300140018a610002284c00f80030012011c06582871565000600f800900022bd43504001803e034c03c8009040204a400180050076003c02380cb14c219e401a80011ce63a3415e82270a9e00cc55a400f803e01e406980050006002406582910f920f740b08ab30c42003c05c820102ce00e401d81290055003e00f8009008e032c0018a61050e284a001c01f0196000c00783bb00220a941518a40802300240088003001e433400b80470b52099c3d7881706aa11441ca88a70ce60eec00c814901a6297a008c01f0006003c42f803507c243340c780170776032c50580d3212a0a8c37d8a10801f007c0048003026e00445498355072e011c06580d300f22a9401a83c1003629a4039845509fa003c50d401b803e000c0088009008e032c10a801515ae29fc1198a36802f007c00183bb026e002402380cb141e29741438a908023004400b90e9000604dc00182230dd60ef40968009008e)) (q (ReplayFast.packedGroup 3 0xc7455a400b83be000400280030012011c006821502aa00542568ab314ee1c9404e8a2e800f007c00280031426002402380cb157a19d40038ab500160a84545400b803e0014001800f14ee01e401a80d30012011c065800b145e23940e4400b803e001c001800501a62a740078a77078e284c55e83a90012011c06586750eaa000403c8ecb003e077c84a864707be055c01a8003156a136c53b8009008e16a40a8818915660cb485a832708d21724073805f0cde0b0c4088265059e02f4774400783be007c0028003001e29dc55e8a13000201e401a80d3001205a40038a8b0022055c1ef90950c8e030c00590b500a6) (q (ReplayFast.packedGroup 1 0x34c03c8a9d006a00040058abd000e080451785cb1fde1eec3e1882f1566007c2e581530012011c2d380cb0cea000c119878115fe29dc26d808f0116) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30333 : (runProg 6 (evenMask 217) (s30333,get4 s30333 0) p30333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h98 h103 h119 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z4703,Z1003,Z1003⟩,⟨(R u98 Z1752 98),Z5721,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1183 119),(R (R Z4820 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u98 Z1951 98),Z6205,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2764,Z7362,Z2764,Z2764⟩⟩,⟨⟨(R Z506 u76 76),Z4138,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1355,(R (R Z5080 u84 84) u103 103),Z1355,Z1355⟩,⟨Z2175,Z6602,Z2175,Z2175⟩,⟨Z2979,Z7640,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z758 80),Z4402,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1485 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6816,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4764 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R Z1813 u97 97) u103 103),Z5954,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7122,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨Z1214,(R (R Z4840 u8 8) u72 72),Z1214,Z1214⟩,⟨(R Z1998 u55 55),Z6270,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2784,Z7501,Z2784,Z2784⟩⟩,⟨⟨Z538,Z4199,Z538,Z538⟩,⟨Z1386,Z5141,Z1386,Z1386⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,⟨(R u124 Z3028 124),Z7718,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4487,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5433,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1127,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1127,Z1127⟩,⟨(R u98 Z1845 98),Z6034,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2603 113),Z7233,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3994 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4860 u8 8) u72 72) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2047,Z6414,Z2047,Z2047⟩,⟨(R u64 Z2858 64),Z7543,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4239,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1411,Z5243,Z1411,Z1411⟩,⟨Z2238,Z6745,Z2238,Z2238⟩,⟨(R u124 Z3088 124),Z7798,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4534,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5482 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6887,Z2382,Z2382⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,(R (R Z4802 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1863,Z6118,Z1863,Z1863⟩,⟨(R u124 Z2659 124),Z7308,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,(R (R Z4022 u8 8) u72 72),Z459,Z459⟩,⟨Z1327,(R (R Z4883 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6486,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z7582,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4314,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1446 124),Z5283,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2271 124),Z6793,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R Z985 u84 84),(R Z4626 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u80 Z2468 80),Z6959,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1007,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1007,Z1007⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5754,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z7054,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1192 119),(R (R Z4826 u8 8) u72 72),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u98 Z1962 98),Z6214,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2772,Z7371,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u76 76),Z4147,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1359,Z5092,Z1359,Z1359⟩,⟨(R u98 Z2179 98),Z6622,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u124 Z2986 124),Z7654,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4422,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1490 93),(R Z5377 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6822,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z4770 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z7176,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R Z1225 u8 8),(R (R Z4844 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2002 u55 55),Z6350,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z7506,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R Z561 u76 76),Z4210,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨Z2217,Z6722,Z2217,Z2217⟩,⟨(R u127 (R u124 Z3032 124) 127),Z7771,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4498,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6858,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1135,Z1135⟩,⟨Z1849,Z6054,Z1849,Z1849⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7243,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4002 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2056 u8 8),Z6426,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u119 Z2869 119),Z7552,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4255 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1415,Z5249,Z1415,Z1415⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨(R u124 Z3098 124),Z7809,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z953,Z4546,Z953,Z953⟩,⟨(R u29 Z1565 29),Z5522,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6896,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,(R (R Z4806 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u45 Z1873 45),Z6142,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 Z2671 124),Z7321,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4030 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1332,(R (R Z4889 u8 8) u72 72),Z1332,Z1332⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,⟨(R Z2942 u125 125),Z7607,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z709 80),Z4330,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),(R Z5314 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2280 124),Z6798,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z991,(R Z4642 u103 103),Z991,Z991⟩,⟨(R u80 Z1640 80),Z5636,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2479 80),Z6966,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z4756 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z7082,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3852,Z255,Z255⟩,⟨Z1201,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1201,Z1201⟩,⟨(R u98 Z1967 98),Z6242,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2776,Z7385,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z518 12),(R Z4159 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1369,Z5105,Z1369,Z1369⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨Z2990,Z7667,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4435,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6831,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R (R Z4774 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1826,Z5994,Z1826,Z1826⟩,⟨Z2575,Z7183,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3935,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1231,(R (R Z4850 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2032,Z6367,Z2032,Z2032⟩,⟨(R u119 (R Z2836 u103 103) 119),Z7517,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨(R u12 Z567 12),Z4219,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1401,Z5208,Z1401,Z1401⟩,⟨Z2225,Z6729,Z2225,Z2225⟩,⟨(R u127 Z3038 127),Z7777,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z905,Z4514,Z905,Z905⟩,⟨(R u93 Z1530 93),Z5460,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6866,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨Z1854,Z6074,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4010 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1292 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,⟨(R u119 Z2876 119),Z7570,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4270 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1421 12),Z5268,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2249 12),Z6759,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7821,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z959,(R Z4590 u103 103),Z959,Z959⟩,⟨(R u93 Z1582 93),Z5557,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6920,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3763,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1173 u55 55),(R (R Z4811 u8 8) u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6162,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7337,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z476,(R (R Z4042 u8 8) u72 72),Z476,Z476⟩,⟨Z1344,(R (R Z4896 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2159,Z6570,Z2159,Z2159⟩,⟨Z2965,Z7618,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),Z4370,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6804,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3279 64)⟩,⟨⟨Z995,Z4659,Z995,Z995⟩,⟨(R u80 Z1649 80),Z5676,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2493 49),Z6976,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1787,(R Z5817 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2529 49),Z7089,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3856,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1206,(R (R Z4834 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1978,Z6262,Z1978,Z1978⟩,⟨Z2780,Z7493,Z2780,Z2780⟩⟩,⟨⟨Z524,Z4171,Z524,Z524⟩,⟨Z1382,(R Z5119 u103 103),Z1382,Z1382⟩,⟨Z2199,Z6678,Z2199,Z2199⟩,⟨(R (R Z3020 u60 60) u63 63),Z7698,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4455,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5423 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3680,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1120,(R (R Z4778 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1836,Z6010,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7216,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,(R (R Z3983 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1249 u84 84),(R (R Z4854 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2038,Z6382,Z2038,Z2038⟩,⟨(R u64 Z2854 64),Z7534,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4230,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨Z2233,Z6737,Z2233,Z2233⟩,⟨(R u124 Z3081 124),Z7784,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z926,(R Z4523 u103 103),Z926,Z926⟩,⟨(R u93 Z1534 93),Z5469,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6872,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1146,Z1146⟩,⟨(R u98 Z1858 98),Z6094,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2651,Z7273,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4015 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R Z2892 u128 128),Z7575,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4298 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1430 12),Z5275,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2257 12),Z6771,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3169 64),Z7835,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z980,Z4603,Z980,Z980⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5601,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6951,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3794,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1179,(R (R Z4816 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1946 u34 34),Z6186,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2750,Z7345,Z2750,Z2750⟩⟩,⟨⟨Z495,(R Z4126 u84 84),Z495,Z495⟩,⟨Z1349,Z5059,Z1349,Z1349⟩,⟨Z2166,Z6579,Z2166,Z2166⟩,⟨(R u124 Z2973 124),Z7635,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z750,Z4379,Z750,Z750⟩,⟨(R u29 Z1478 29),(R Z5330 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2302 45),Z6810,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩,⟨⟨Z999,Z4678,Z999,Z999⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7004,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z4714,Z1004,Z1004⟩,⟨(R u98 Z1755 98),Z5723,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2512 113),Z7037,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1184 119),(R (R Z4821 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1953,Z6206,Z1953,Z1953⟩,⟨Z2768,Z7363,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1356,(R Z5081 u84 84),Z1356,Z1356⟩,⟨(R u98 Z2176 98),Z6606,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u124 Z2983 124),Z7641,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z767,Z4407,Z767,Z767⟩,⟨(R u93 Z1486 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6818,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,(R (R Z4766 u8 8) u72 72),Z1096,Z1096⟩,⟨(R (R Z1814 u97 97) u103 103),Z5958,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z7138,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3873,Z283,Z283⟩,⟨Z1216,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1216,Z1216⟩,⟨Z1999,Z6274,Z1999,Z1999⟩,⟨Z2785,Z7503,Z2785,Z2785⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨Z1388,Z5150,Z1388,Z1388⟩,⟨Z2213,Z6715,Z2213,Z2213⟩,⟨(R u124 Z3029 124),Z7725,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6854,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1132,Z1132⟩,⟨(R u98 Z1846 98),Z6038,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2604 113),Z7239,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3995 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,(R (R Z4861 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2052 u8 8),Z6415,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2859,Z7544,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z585 12),Z4246,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨Z2239,Z6748,Z2239,Z2239⟩,⟨(R u124 Z3092 124),Z7803,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4535,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),Z5490,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6888,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z4803 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1864,Z6122,Z1864,Z1864⟩,⟨(R u124 Z2662 124),Z7312,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4023 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1328,(R (R Z4884 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z7583,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4318,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1452 124),(R Z5286 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),Z6794,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z986 u84 84),(R Z4627 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u64 Z1624 64),Z5618,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2470 80),Z6962,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,(R (R Z4753 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5762 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2519 113),Z7055,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1193 119),(R (R Z4827 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u98 Z1963 98),Z6222,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2773,Z7372,Z2773,Z2773⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨Z1360,Z5093,Z1360,Z1360⟩,⟨(R u98 Z2180 98),Z6630,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u124 Z2987 124),Z7655,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4423,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1491 93),(R Z5386 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R (R Z4771 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7177,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨(R Z1226 u8 8),(R (R Z4845 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2003 u55 55),Z6354,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7514,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4211,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,Z5176,Z1395,Z1395⟩,⟨Z2220,Z6724,Z2220,Z2220⟩,⟨(R u124 Z3034 124),Z7773,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z883,Z4499,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5450,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6861,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1137,Z1137⟩,⟨Z1850,Z6058,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7246,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4003 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6430,Z2067,Z2067⟩,⟨(R u119 Z2870 119),Z7559,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4262 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1416 12),(R Z5250 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨(R (R u124 Z3099 124) u128 128),Z7810,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z954,Z4547,Z954,Z954⟩,⟨(R u29 Z1567 29),(R Z5524 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6906,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨(R Z1170 u55 55),(R (R Z4807 u8 8) u72 72),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨(R u45 Z1885 45),Z6146,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2677 u84 84),Z7325,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4031 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1333,(R (R Z4890 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2152,Z6514,Z2152,Z2152⟩,⟨Z2946,Z7612,Z2946,Z2946⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨(R u29 Z1470 29),(R Z5316 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2282 124),Z6799,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z992,(R Z4643 u103 103),Z992,Z992⟩,⟨Z1643,Z5648,Z1643,Z1643⟩,⟨(R Z2482 u128 128),Z6971,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1770,Z5777,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z7083,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3853,Z256,Z256⟩,⟨Z1202,(R (R Z4831 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u98 Z1968 98),Z6246,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2777,Z7390,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),Z4162,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨Z2192,Z6654,Z2192,Z2192⟩,⟨Z2991,Z7668,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4439 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5399 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),Z6832,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3675,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1117,(R (R Z4775 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z7203,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3978 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1236,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨Z2033,Z6370,Z2033,Z2033⟩,⟨Z2840,Z7519,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z568 12),(R Z4223 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1402,Z5209,Z1402,Z1402⟩,⟨Z2229,Z6734,Z2229,Z2229⟩,⟨(R u127 Z3042 127),Z7779,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z906,Z4518,Z906,Z906⟩,⟨(R u93 Z1531 93),Z5464,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6867,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1143,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1143,Z1143⟩,⟨(R u98 Z1855 98),Z6078,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2628,Z7263,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4011 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1293 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6451,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2878,Z7571,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4274 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,(R Z5269 u103 103),Z1424,Z1424⟩,⟨(R u12 Z2251 12),Z6767,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7824,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z960,(R Z4591 u103 103),Z960,Z960⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5587,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2412 109),Z6946,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3501⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1175,(R (R Z4813 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1924,Z6170,Z1924,Z1924⟩,⟨Z2734,Z7338,Z2734,Z2734⟩⟩,⟨⟨Z478,(R (R Z4043 u8 8) u72 72),Z478,Z478⟩,⟨Z1345,(R (R Z4899 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2160 u34 34),Z6574,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z2967 u60 60),Z7620,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4371,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5323 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z6806,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3280 64)⟩,⟨⟨Z996,Z4666,Z996,Z996⟩,⟨(R Z1654 u128 128),Z5678,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2494 49),Z7001,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1788,(R Z5823 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z7095,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3857,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1208,(R (R Z4836 u8 8) u72 72),Z1208,Z1208⟩,⟨Z1984,Z6265,Z1984,Z1984⟩,⟨Z2781,Z7494,Z2781,Z2781⟩⟩,⟨⟨Z525,Z4175,Z525,Z525⟩,⟨Z1383,Z5120,Z1383,Z1383⟩,⟨Z2209,Z6681,Z2209,Z2209⟩,⟨(R (R Z3021 u60 60) u63 63),Z7699,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6849,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R Z4779 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1837,Z6018,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7227,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z316,(R (R (R Z3986 u8 8) u72 72) u84 84),Z316,Z316⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4855 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2041,Z6394,Z2041,Z2041⟩,⟨(R u64 Z2855 64),Z7539,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4231,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1408,Z5218,Z1408,Z1408⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,⟨(R u124 Z3082 124),Z7785,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z927,Z4527,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5471,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6875,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,(R (R Z4799 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u98 Z1859 98),Z6102,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2652 u60 60),Z7278,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6470,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4306 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1435 u60 60),(R Z5277 u103 103),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u12 Z2260 12),Z6772,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3170 64),Z7846,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z981,Z4607,Z981,Z981⟩,⟨(R u93 Z1593 93),Z5604,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6952,Z2435,Z2435⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3795,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1180,(R (R Z4817 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1947 u34 34),Z6190,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2754,Z7346,Z2754,Z2754⟩⟩,⟨⟨Z502,(R Z4127 u84 84),Z502,Z502⟩,⟨Z1350,Z5060,Z1350,Z1350⟩,⟨(R u98 Z2170 98),Z6582,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z2975 124),Z7636,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4383,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1479 29),(R Z5341 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2303 45),Z6811,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3317⟩,⟨⟨Z1000,Z4679,Z1000,Z1000⟩,⟨(R u98 Z1749 98),Z5708,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2507 113),Z7016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z4715,Z1005,Z1005⟩,⟨(R u98 Z1756 98),(R Z5728 u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2514 113),Z7042,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u119 Z1187 119),(R (R Z4822 u8 8) u72 72),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u98 Z1956 98),Z6207,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2769,Z7364,Z2769,Z2769⟩⟩,⟨⟨(R Z508 u76 76),Z4143,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1357,Z5089,Z1357,Z1357⟩,⟨(R u98 Z2177 98),Z6610,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u124 Z2984 124),Z7652,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z776,Z4414,Z776,Z776⟩,⟨(R u93 Z1487 93),(R Z5375 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6820,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1101,Z1101⟩,⟨(R Z1815 u97 97),Z5962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,⟨Z1219,(R (R Z4842 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2000 u55 55),Z6282,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2786,Z7504,Z2786,Z2786⟩⟩,⟨⟨(R Z559 u76 76),Z4203,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1391,Z5163,Z1391,Z1391⟩,⟨Z2214,Z6718,Z2214,Z2214⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7769,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4491,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5435 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6856,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨(R u98 Z1847 98),Z6046,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2605 113),Z7240,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3998 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u8 8),Z6418,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2860 64),Z7546,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4247,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1413,Z5247,Z1413,Z1413⟩,⟨Z2240,Z6752,Z2240,Z2240⟩,⟨(R u124 Z3093 124),Z7805,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R u29 Z1556 29),Z5495,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z6892,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R Z4804 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1869,Z6134,Z1869,Z1869⟩,⟨(R u124 Z2665 124),Z7315,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z465,(R (R Z4026 u8 8) u72 72),Z465,Z465⟩,⟨Z1329,(R (R Z4885 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6502,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7585,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R (R Z1460 u76 76) u84 84),Z5298,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u124 Z2276 124),Z6795,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z988,(R Z4630 u103 103),Z988,Z988⟩,⟨(R Z1627 u16 16),Z5621,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2472,Z6964,Z2472,Z2472⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4754 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5764 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7057,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R u119 Z1194 119),(R (R Z4828 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1964,Z6238,Z1964,Z1964⟩,⟨Z2774,Z7378,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z513 12),Z4155,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1362,Z5102,Z1362,Z1362⟩,⟨(R u98 Z2182 98),Z6634,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 Z2988 124),Z7660,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4426,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),(R Z5388 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6824,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,(R (R Z4772 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z7180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1227 u8 8),(R (R Z4847 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7515,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R Z563 u76 76),Z4214,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1396,(R Z5193 u84 84),Z1396,Z1396⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨(R u124 Z3035 124),Z7774,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z894,Z4506,Z894,Z894⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1138,Z1138⟩,⟨Z1852,Z6066,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z7257,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4006 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z6438,Z2068,Z2068⟩,⟨(R u119 Z2872 119),Z7567,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4265 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1418,Z5253,Z1418,Z1418⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,⟨(R (R u124 Z3100 124) u128 128),Z7818,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z957,(R Z4558 u103 103),Z957,Z957⟩,⟨(R u93 Z1580 93),Z5547,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),Z6910,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R Z1171 u55 55),(R (R Z4808 u8 8) u72 72),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨(R u109 Z1905 109),Z6150,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7332,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4034 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1335,(R (R Z4892 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2157 u34 34),Z6522,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2953,Z7613,Z2953,Z2953⟩⟩,⟨⟨Z724,(R Z4338 u103 103),Z724,Z724⟩,⟨(R u29 Z1472 29),(R Z5317 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2285 124),Z6800,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z993,Z4651,Z993,Z993⟩,⟨(R u80 Z1644 80),Z5666,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2490 49),Z6973,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z4758 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1782,(R Z5794 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z7084,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z3854,Z264,Z264⟩,⟨Z1203,(R (R Z4832 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u98 Z1969 98),Z6250,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2778,Z7489,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z521 12),Z4163,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2197,Z6662,Z2197,Z2197⟩,⟨Z2997,Z7680,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4442,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1500,(R Z5403 u84 84),Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),Z6833,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1118,Z1118⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z7207,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,(R (R Z3979 u8 8) u72 72),Z298,Z298⟩,⟨Z1242,(R (R Z4852 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2035,Z6374,Z2035,Z2035⟩,⟨(R u64 Z2851 64),Z7531,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4226,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1403,Z5212,Z1403,Z1403⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨(R u127 Z3044 127),Z7780,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z907,Z4519,Z907,Z907⟩,⟨(R u93 Z1532 93),(R Z5465 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6869,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1144,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1144,Z1144⟩,⟨(R u98 Z1856 98),Z6082,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2649 u60 60),Z7266,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4013 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z4874 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),Z6458,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2879,Z7572,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4286 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1425 12),Z5271,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2253,Z6768,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7825,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,Z4595,Z962,Z962⟩,⟨(R u93 Z1590 93),(R Z5590 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6947,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3773,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R (R Z4814 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1940,Z6178,Z1940,Z1940⟩,⟨Z2748,Z7341,Z2748,Z2748⟩⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,⟨Z1347,(R Z5057 u84 84),Z1347,Z1347⟩,⟨(R Z2161 u34 34),Z6575,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z2968 u60 60),Z7625,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4375,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5325 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z6807,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3284 64)⟩,⟨⟨Z997,Z4667,Z997,Z997⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z7002,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3620,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1083 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5907,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1210,(R (R Z4838 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1990,Z6266,Z1990,Z1990⟩,⟨Z2782,Z7495,Z2782,Z2782⟩⟩,⟨⟨Z528,Z4183,Z528,Z528⟩,⟨Z1384,Z5125,Z1384,Z1384⟩,⟨Z2210,Z6682,Z2210,Z2210⟩,⟨(R Z3023 u60 60),Z7706,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4471,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5427,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6850,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3684,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1122,(R (R Z4780 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7229,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,(R (R Z3990 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1251 u72 72),(R (R Z4857 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2042,Z6402,Z2042,Z2042⟩,⟨Z2856,Z7540,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z579 12),Z4234,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2236,Z6742,Z2236,Z2236⟩,⟨(R u124 Z3086 124),Z7789,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4530,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),Z5476,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6876,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4800 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u98 Z1860 98),Z6106,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2653 u60 60),Z7281,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1322,Z1322⟩,⟨(R u45 Z2095 45),Z6474,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),Z7580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,(R Z4307 u84 84),Z671,Z671⟩,⟨Z1440,Z5279,Z1440,Z1440⟩,⟨(R Z2263 u60 60),Z6773,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3183⟩,⟨⟨(R Z983 u84 84),(R Z4623 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5608,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u64 Z2452 64),Z6953,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3528⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3797,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u119 Z1181 119),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1948,Z6198,Z1948,Z1948⟩,⟨Z2762,Z7347,Z2762,Z2762⟩⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,⟨Z1353,(R Z5065 u103 103),Z1353,Z1353⟩,⟨(R u98 Z2171 98),Z6590,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z2976 124),Z7637,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4395,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1483 29),(R Z5345 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z6812,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3319⟩,⟨⟨Z1001,Z4686,Z1001,Z1001⟩,⟨(R u98 Z1750 98),(R Z5709 u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2508 113),Z7017,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R (R Z4751 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5730 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z7046,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1190 119),(R (R Z4824 u8 8) u72 72),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u98 Z1957 98),Z6210,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2771,Z7370,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),Z4146,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1358,Z5090,Z1358,Z1358⟩,⟨Z2178,Z6618,Z2178,Z2178⟩,⟨(R u124 Z2985 124),Z7653,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4415,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1489 93),(R Z5376 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6821,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R Z4769 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),Z5966,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7175,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨(R Z1224 u8 8),(R (R Z4843 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2001 u55 55),Z6286,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7505,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4206,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1392,(R Z5165 u103 103),Z1392,Z1392⟩,⟨Z2215,Z6719,Z2215,Z2215⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7770,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6857,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1134,Z1134⟩,⟨(R u98 Z1848 98),Z6050,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7241,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3999 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2055 u8 8),Z6422,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u119 Z2867 119),Z7547,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4254 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1414,Z5248,Z1414,Z1414⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,⟨(R u124 Z3094 124),Z7806,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z941,Z4539,Z941,Z941⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6894,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1165,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1165,Z1165⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u124 Z2668 124),Z7320,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z466,(R (R Z4027 u8 8) u72 72),Z466,Z466⟩,⟨Z1330,(R (R Z4887 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2133 u97 97),Z6506,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2939 113),Z7606,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4327,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R Z5313 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2279,Z6797,Z2279,Z2279⟩,(R Z3209 u125 125)⟩,⟨⟨Z990,(R Z4635 u103 103),Z990,Z990⟩,⟨(R u80 Z1638 80),(R Z5630 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2476 80),Z6965,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4755 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5772,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2522,Z7061,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3850,Z247,Z247⟩,⟨Z1195,(R (R Z4829 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1966,Z6241,Z1966,Z1966⟩,⟨Z2775,Z7383,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z516 12),(R Z4158 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1368,Z5103,Z1368,Z1368⟩,⟨Z2185,Z6642,Z2185,Z2185⟩,⟨Z2989,Z7661,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4430,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5390 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6830,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z4773 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7181,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3889,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1229,(R (R Z4849 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2031,Z6366,Z2031,Z2031⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7516,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨Z564,Z4215,Z564,Z564⟩,⟨Z1400,(R Z5199 u84 84),Z1400,Z1400⟩,⟨Z2224,Z6726,Z2224,Z2224⟩,⟨(R u127 Z3037 127),Z7776,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z904,Z4507,Z904,Z904⟩,⟨(R u93 Z1529 93),(R Z5456 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6864,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1140,Z1140⟩,⟨Z1853,Z6070,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7259,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4007 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z6442,Z2070,Z2070⟩,⟨(R u119 Z2873 119),Z7569,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z618,(R Z4266 u84 84),Z618,Z618⟩,⟨(R u12 Z1419 12),Z5258,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2246 12),Z6758,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7820,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z958,(R Z4559 u103 103),Z958,Z958⟩,⟨(R u93 Z1581 93),Z5555,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6919,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3762,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1172 u55 55),(R (R Z4809 u8 8) u72 72),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u109 Z1906 109),Z6158,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7336,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4035 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1336,(R (R Z4894 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z2158 u34 34),Z6526,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2964,Z7615,Z2964,Z2964⟩⟩,⟨⟨Z741,Z4354,Z741,Z741⟩,⟨(R u29 Z1473 29),(R Z5318 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2290 u76 76),Z6801,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u64 Z3278 64)⟩,⟨⟨Z994,Z4655,Z994,Z994⟩,⟨(R u80 Z1646 80),Z5674,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2492 49),Z6975,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1783,Z5812,Z1783,Z1783⟩,⟨(R u49 Z2527 49),Z7087,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨Z1205,(R (R Z4833 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1974,Z6258,Z1974,Z1974⟩,⟨Z2779,Z7490,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),Z4167,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨Z2999,Z7697,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4454,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5419,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6834,Z2329,Z2329⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z4777 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1835,Z6006,Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z7215,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3982 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4853 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2036,Z6378,Z2036,Z2036⟩,⟨Z2853,Z7533,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z573 12),Z4227,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1406,(R Z5214 u103 103),Z1406,Z1406⟩,⟨Z2232,Z6736,Z2232,Z2232⟩,⟨(R u124 Z3080 124),Z7782,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z908,(R Z4522 u103 103),Z908,Z908⟩,⟨(R u93 Z1533 93),Z5467,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6871,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1145,Z1145⟩,⟨(R u98 Z1857 98),Z6090,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2650 u60 60),Z7267,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4014 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),Z6462,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2885,Z7573,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1427 12),Z5273,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2255 12),Z6770,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3158,Z7834,Z3158,Z3158⟩⟩,⟨⟨Z979,Z4599,Z979,Z979⟩,⟨(R u93 Z1591 93),Z5598,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6950,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3793,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u119 Z1178 119),(R (R Z4815 u8 8) u72 72),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1945 u34 34),Z6182,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2749,Z7344,Z2749,Z2749⟩⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,⟨Z1348,Z5058,Z1348,Z1348⟩,⟨(R Z2162 u34 34),Z6578,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2970 u60 60),Z7634,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4378,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5328 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z6809,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩,⟨⟨Z998,Z4675,Z998,Z998⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5691,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7003,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1091,(R (R Z4763 u8 8) u72 72),Z1091,Z1091⟩,⟨(R (R Z1812 u97 97) u103 103),Z5935,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z7121,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1212,(R (R Z4839 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1995,Z6267,Z1995,Z1995⟩,⟨Z2783,Z7496,Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4190 u84 84),Z531,Z531⟩,⟨Z1385,(R Z5130 u103 103),Z1385,Z1385⟩,⟨Z2211,Z6683,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3026 124) 127),Z7713,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4483 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5431,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3688,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1124,(R (R Z4782 u8 8) u72 72),Z1124,Z1124⟩,⟨(R Z1844 u34 34),Z6030,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7231,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3991 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4859 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2044,Z6406,Z2044,Z2044⟩,⟨(R u64 Z2857 64),Z7541,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4235,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1410,(R Z5239 u103 103),Z1410,Z1410⟩,⟨Z2237,Z6743,Z2237,Z2237⟩,⟨(R u124 Z3087 124),Z7797,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4531,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1553,Z5477,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6885,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1149,(R (R Z4801 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1862,Z6114,Z1862,Z1862⟩,⟨(R Z2654 u60 60),Z7285,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z6482,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7581,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4313,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1443 124),Z5281,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2269,Z6774,Z2269,Z2269⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z984 u84 84),(R Z4625 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5610,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2457 u16 16),Z6954,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3531⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3799,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1182,(R (R Z4819 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z1950 u34 34),Z6202,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2763,Z7348,Z2763,Z2763⟩⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,⟨Z1354,(R Z5075 u84 84),Z1354,Z1354⟩,⟨Z2172,Z6594,Z2172,Z2172⟩,⟨Z2978,Z7638,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z757 80),Z4399,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1484 93),(R Z5352 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3320⟩,⟨⟨Z1002,Z4687,Z1002,Z1002⟩,⟨(R u98 Z1751 98),Z5713,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2510 113),Z7022,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30333 ok30333)
