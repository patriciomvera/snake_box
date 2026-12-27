import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s41201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135041812513980628) (lf 9076590795872761413646) (lf 155653)) (node (lf 1269907) (lf 138549405138974) (lf 8560181064089500958776) (lf 1269907)) (node (lf 34638441930791) (lf 7895981175048344272936) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 134150821412896) (lf 14430134419) (lf 14430134419))) (node (node (lf 40134925950981) (lf 3457297) (lf 9076861015148939018260) (lf 40134925950981)) (node (lf 88859811120682653817520134) (lf 16913031360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 94905178124558540946620442) (lf 1135023665873322028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159531028632) (lf 639585916024897544) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 95668115988618) (lf 3359035) (lf 1071953475719790624) (lf 95668115988618)) (node (lf 3154468875) (lf 918839887301017624) (lf 3154468875) (lf 3154468875)) (node (lf 125908377247941) (lf 138550679552054) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8781442887394336833544) (lf 1990819) (lf 1990819))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 8781587017975575740452) (lf 7822230220957683957892)) (node (lf 131403384938639) (lf 1008916278163341340) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 698139315498287116) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597587) (lf 974965) (lf 9076734911060837531662) (lf 1597587)) (node (lf 18144022421519) (lf 105564660326444) (lf 8707800059272789360708) (lf 18144022421519)) (node (lf 135802505339063) (lf 1135007172930224168) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443416787) (lf 891803996086911014) (lf 16443416787) (lf 16443416787))) (node (node (lf 7379454317793297612932) (lf 3375389) (lf 8560027923010472411158) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 15033983054) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559221) (lf 123158188638254) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 7231790284410349322248) (lf 1826971) (lf 1826971))) (node (node (lf 3288604685) (lf 3375433) (lf 1107993268392067104) (lf 3288604685)) (node (lf 59926403915789) (lf 138548666286104) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 117660629778510) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 87421443301523) (lf 83568118751256) (lf 8707691956389057855526) (lf 87421443301523)) (node (lf 106114751783085) (lf 864783498035396638) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 698140415144149006) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 9076689873965052117004) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 13221568645) (lf 139104060407996) (lf 891794094777696276) (lf 13221568645)) (node (lf 2214846489) (lf 123156979630115) (lf 9076843028238220197958) (lf 2214846489)) (node (lf 31339772715033) (lf 138549740027944) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 1062950677531951160) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 5167489035) (lf 3309861) (lf 8560181045397803286550) (lf 5167489035)) (node (lf 57728186064937) (lf 864778000074522648) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575599) (lf 900825490670551092) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 747672307484590088) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013707411) (lf 3424597) (lf 1099008059235991584) (lf 12013707411)) (node (lf 103915460010125) (lf 6641584557038233780252) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532530700077023300) (lf 138553499123784) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108203214782563847118569510) (lf 9076897037348888281096) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7896026205551422750854) (lf 810737553593761820) (lf 7231952435987167510576) (lf 7896026205551422750854)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 738675560972320788) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944113) (lf 747675606019473422) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 9002803822876323872788) (lf 4765048839)) (node (lf 125905692598437) (lf 123158390030390) (lf 125905692598437) (lf 125905692598437)) (node (lf 101716973658265) (lf 918839888643194924) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116066455) (lf 1099005862830047336) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 918828892453707914) (lf 3359023) (lf 1062939679260966944) (lf 918828892453707914)) (node (lf 97318121808009) (lf 7379481339386699038744) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115490054320) (lf 1008922876843819060) (lf 106115490054320) (lf 106115490054320)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877))) (node (node (lf 99516071190675) (lf 3195235) (lf 8560081973902582349860) (lf 99516071190675)) (node (lf 91277957880799342247591950) (lf 7527082315773431414812) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455598217) (lf 698139315229851656) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 738667307118886924) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715094462613) (lf 138551552606236) (lf 8560226095687728234544) (lf 101715094462613)) (node (lf 134702322573477) (lf 1135017067863932958) (lf 134702322573477) (lf 134702322573477)) (node (lf 663631) (lf 1044920335768289302) (lf 663631) (lf 663631)) (node (lf 7986913395) (lf 7674584203072756809742) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1138821) (lf 9298262528114529304756) (lf 8560172033800502018062) (lf 1138821)) (node (lf 85835946946058649289785356) (lf 783718705078321192) (lf 9076734934150581715000) (lf 85835946946058649289785356)) (node (lf 34638307581975) (lf 7379481348182792060968) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 747687708499165220) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 40134926082057) (lf 3195157) (lf 792716001010778134) (lf 40134926082057)) (node (lf 127005338443943) (lf 109964249645128) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548443) (lf 864790096179003438) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 6789041405042750504968) (lf 1007709) (lf 1007709))) (node (node (lf 2214715405) (lf 3522875) (lf 891813885987192864) (lf 2214715405)) (node (lf 11745452171) (lf 123158188458008) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 918844288031883336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7674674271766769500168) (lf 7852597349) (lf 7852597349))) (node (node (lf 47830433718291) (lf 774708756306296856) (lf 9003056033251550101540) (lf 47830433718291)) (node (lf 8781505959783715651726) (lf 1135019266753003548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 7305703363693911605260) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1409359877) (lf 974905) (lf 9076861011850404134926) (lf 1409359877)) (node (lf 86441664369572614550798358) (lf 918828892922937388) (lf 8707908145663846449220) (lf 86441664369572614550798358)) (node (lf 135801968418967) (lf 954868685393788968) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832804037) (lf 1071947981182058534) (lf 14832804037) (lf 14832804037))) (node (node (lf 1006739467) (lf 3490077) (lf 7674638250666331865110) (lf 1006739467)) (node (lf 26940786663433) (lf 138552692867139) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058221) (lf 1008918478394589230) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 8707529810309797806088) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5436088329) (lf 3375437) (lf 1071965570347876384) (lf 5436088329)) (node (lf 90673421238059478307602444) (lf 1135024764042788888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 123159530963028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 963853888912908312) (lf 8707745999584586399782) (lf 118208171548823)) (node (lf 97318457409704) (lf 1008898686111252510) (lf 97318457409704) (lf 97318457409704)) (node (lf 130306960629957) (lf 738675560569667598) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 8707908114877520871436) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 11074183301) (lf 16510730462) (lf 1098959680723746836) (lf 11074183301)) (node (lf 1351843) (lf 138551552753710) (lf 8781695128555888640080) (lf 1351843)) (node (lf 3825639465) (lf 1135024765116530728) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419007622332438) (lf 1062957274601717828) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 5167751181) (lf 3260711) (lf 9002947939163911618582) (lf 5167751181)) (node (lf 89464347826477860678565896) (lf 1134993977716752408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819292319) (lf 963875885453852724) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 891787497707929608) (lf 6376054863) (lf 6376054863))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 1108019656671526944) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 1134999475543408668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 1135023668020805708) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 7305550241306580729868) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 918820090991370268) (lf 8707691961886615994416) (lf 31337759301653)) (node (lf 31339638464533) (lf 7379517371482252951582) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 936833944576983060) (lf 61028197523471) (lf 61028197523471)) (node (lf 893033) (lf 891790796242812942) (lf 893033) (lf 893033)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 9002839851673342902292) (lf 13355786375)) (node (lf 125906229502117) (lf 109964250579016) (lf 125906229502117) (lf 125906229502117)) (node (lf 864792845495992472) (lf 123158188621868) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14430150809) (lf 1108015261108060268) (lf 14430150809) (lf 14430150809))) (node (node (lf 2080497675) (lf 3506479) (lf 828753594659684384) (lf 2080497675)) (node (lf 128104447385737) (lf 864790094702608408) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 900825490804768822) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3285391) (lf 7674674287159932289060) (lf 99516339658901)) (node (lf 97318524510351) (lf 1008906382558543900) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 747682759421771784) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 882782497342226444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12416393367) (lf 878296495940796446) (lf 9076734929752535203888) (lf 12416393367)) (node (lf 101716973625493) (lf 123155906150430) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 90170355646496) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 9076536752677232869390) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138823) (lf 7986667575) (lf 7674737325460087685134) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 900827139132686376) (lf 9003074058645175894072) (lf 85837127663780156267462668)) (node (lf 93696104703966975552176150) (lf 7379508369780556333096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327672045589) (lf 891802896575283236) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 110512261111943) (lf 3211543) (lf 1044917583901622294) (lf 110512261111943)) (node (lf 127005875364007) (lf 112155421147203) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466539) (lf 7379517380278345973806) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 8707502788712033533960) (lf 680011) (lf 680011))) (node (node (lf 3288457225) (lf 3195205) (lf 1071957873766367264) (lf 3288457225)) (node (lf 26941055131685) (lf 7822320290746845429784) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 123158725656648) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650327059) (lf 105564056256536) (lf 7231916401692590342182) (lf 30238650327059)) (node (lf 3288719405) (lf 1008922875233206300) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 891797947766325260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 7674674273965792755724) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 2483134469) (lf 7852597305) (lf 7305586274501646270484) (lf 2483134469)) (node (lf 122606218043535) (lf 123156846370860) (lf 9076861041537218084932) (lf 122606218043535)) (node (lf 9076653869361651925142) (lf 7822320299542938452008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 936845489918836784) (lf 14295802005) (lf 14295802005))) (node (node (lf 11476770955) (lf 3440927) (lf 7305739397988488773654) (lf 11476770955)) (node (lf 57727112241161) (lf 6198808653873847435288) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091053) (lf 138550142681134) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 6124994647185017716744) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389090457404407816) (lf 3539277) (lf 1062963868517138464) (lf 10035389090457404407816)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 16913268928) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171532435) (lf 138548666195992) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 1466419) (lf 1008900885134540830) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 882790748645785614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 9076861010750892507148) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1006706695) (lf 135255903944894) (lf 7674584206371291693076) (lf 1006706695)) (node (lf 1351717) (lf 954862087988478004) (lf 9003074071839315427408) (lf 1351717)) (node (lf 106115288719541) (lf 1135002775152082988) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134423) (lf 1044943975603830854) (lf 14430134423) (lf 14430134423))) (node (node (lf 112711552835723) (lf 3408169) (lf 9076861016248450646038) (lf 112711552835723)) (node (lf 128104447402149) (lf 7379454317788934766616) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564831) (lf 7822320306140008218676) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1098953083653980168) (lf 1843423) (lf 1843423))) (node (node (lf 29139004497941) (lf 3391835) (lf 7674593222366639472676) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 1008900885000323100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 138552827101262) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 6493920523659648335884) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143619751945) (lf 107212853329948) (lf 8560172052492199690288) (lf 18143619751945)) (node (lf 93089501971846011145191444) (lf 918839887703670814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 1098963531162615828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892977) (lf 1071934784021987342) (lf 892977) (lf 892977)))) (node (node (node (lf 11208417415) (lf 3293449) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 116561118134339) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516157) (lf 1135017068803457068) (lf 516157) (lf 516157)) (node (lf 15101239497) (lf 6493884492663606050824) (lf 15101239497) (lf 15101239497))) (node (node (lf 5301985295) (lf 3473717) (lf 1098969576328445984) (lf 5301985295)) (node (lf 128105521160329) (lf 7822230218754297856024) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 963875885588070454) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626117) (lf 3539313) (lf 7674728330355460833316) (lf 99516339626117)) (node (lf 131403519221927) (lf 105563585888284) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 891797947497889800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1062926485121400844) (lf 7449976939) (lf 7449976939))) (node (node (lf 12416393353) (lf 105563720015902) (lf 8781713125362212110384) (lf 12416393353)) (node (lf 134702322458773) (lf 1008923974879068190) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 101165472088096) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204363) (lf 16577781943) (lf 8560226076996030562318) (lf 1204363)) (node (lf 990895282651873428) (lf 138549740724264) (lf 8707755023276515573828) (lf 990895282651873428)) (node (lf 101717107957911) (lf 864791195287994408) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 1071946881670430756) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 110512261243017) (lf 3424537) (lf 6493992586751244533782) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 138552156905548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548349) (lf 918839888777412654) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 6051198663690790535176) (lf 1810635) (lf 1810635))) (node (node (lf 5436219407) (lf 3211591) (lf 936856480001851424) (lf 5436219407)) (node (lf 26941055082509) (lf 1008918476918194200) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 963882483328925772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9002893888271801679880) (lf 15906709733) (lf 15906709733))) (node (node (lf 84023517438318590189256710) (lf 900803493190197272) (lf 7231952430489609371686) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 138553498763292) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082829) (lf 1071941932861472780) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 9076680866765797359628) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 4630814725) (lf 139104664527037) (lf 747678904554356756) (lf 4630814725)) (node (lf 999903581552459918) (lf 810743601377476654) (lf 9002947965552190685254) (lf 999903581552459918)) (node (lf 1515577) (lf 1135019267558309928) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1098975076504469552) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624500363) (lf 3178789) (lf 8560172038198548529174) (lf 13624500363)) (node (lf 31338833158153) (lf 1008892088638734360) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309039) (lf 138553498910766) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 7305586267904576503816) (lf 15101304989) (lf 15101304989))) (node (node (lf 1204243) (lf 3457359) (lf 1062977062656868384) (lf 1204243)) (node (lf 97318390243469) (lf 711654508266242076) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 138551887511624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 8781713103371979554824) (lf 7449927719) (lf 7449927719))) (node (node (lf 7895918115861830975622) (lf 774708756574732316) (lf 8707908129171172032550) (lf 7895918115861830975622)) (node (lf 16308936883) (lf 1008901984646184990) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1062934733740933134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 7674512145478718750734) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 7231916391796985692180) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 138550546030644) (lf 9076861061328427384936) (lf 88255274414891845003001860)) (node (lf 106115288719513) (lf 1008905284120641580) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577650887) (lf 1062963871671484496) (lf 16577650887) (lf 16577650887))) (node (node (lf 112711552966797) (lf 3391789) (lf 882795691481792544) (lf 112711552966797)) (node (lf 101716168335497) (lf 7527046284777389129752) (lf 101716168335497) (lf 101716168335497)) (node (lf 869299194305118384) (lf 1008918478797242420) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 6789140484234552836104) (lf 1826975) (lf 1826975))) (node (node (lf 83417800140907063963435012) (lf 3539291) (lf 6789194542823244169252) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 1008901984511967260) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 96767426125872) (lf 13490512009) (lf 13490512009)) (node (lf 860263) (lf 9002677717688710758412) (lf 860263) (lf 860263))) (node (node (lf 10330428900450345598996) (lf 963856087936163868) (lf 8560181059691454447664) (lf 10330428900450345598996)) (node (lf 101716973740197) (lf 123158188507166) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 792718756635082774) (lf 5436465229) (lf 5436465229)) (node (lf 7047094321) (lf 6493992582353198022670) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1122313) (lf 3162383) (lf 9002947938064399990804) (lf 1122313)) (node (lf 56628540203047) (lf 15033958467) (lf 56628540203047) (lf 56628540203047)) (node (lf 516139) (lf 1135019267826745388) (lf 516139) (lf 516139)) (node (lf 1008923978503880856) (lf 7674476113383164837896) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 96217938911367) (lf 3408183) (lf 891809487940616224) (lf 96217938911367)) (node (lf 8560118005452542083208) (lf 7379517368183718068248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412128261) (lf 1008916279908171830) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 7305703361494888349704) (lf 1990891) (lf 1990891))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 8707755005684329529380) (lf 6641530511650192507012)) (node (lf 131403384971431) (lf 138551351279644) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 1071941932593037320) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 6493992581253686394892) (lf 16040943819) (lf 16040943819))) (node (node (lf 253979) (lf 918823944785068062) (lf 8560172056890246201400) (lf 253979)) (node (lf 9002839869819446395028) (lf 864785697729773608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 114359611818016) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461525) (lf 7305703364793423233038) (lf 139104664461525) (lf 139104664461525)))))) (node (node (node (node (node (lf 155655) (lf 1135041812513980596) (lf 7305739393590442262542) (lf 155655)) (node (lf 1269899) (lf 138549068849182) (lf 9076689898154307928120) (lf 1269899)) (node (lf 31339772698647) (lf 1008900885805629480) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 135247849324571) (lf 16309182611) (lf 16309182611))) (node (node (lf 2751668233) (lf 3490065) (lf 9076897043945958047764) (lf 2751668233)) (node (lf 88859811120685952352403462) (lf 918844280247222339) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564861) (lf 1008923975818592300) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 6051171642093026263048) (lf 778333) (lf 778333))) (node (node (lf 95668115988614) (lf 3391803) (lf 1098975073886666784) (lf 95668115988614)) (node (lf 11745468587) (lf 105563317452824) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 1135023666544410678) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 9002803816279254106120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822230220957885309060) (lf 734172511369134104) (lf 9002947946860493013028) (lf 7822230220957885309060)) (node (lf 131404458745999) (lf 1135017067729715228) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 698140415009931276) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 7231871351402665394188) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 7158066364012550996100) (lf 7986913385) (lf 8707908115977032499214) (lf 7158066364012550996100)) (node (lf 52228882882575) (lf 105564659540012) (lf 8781587035567761784900) (lf 52228882882575)) (node (lf 101717107859607) (lf 900825489865244712) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916693) (lf 936839992360697894) (lf 14295916693) (lf 14295916693))) (node (node (lf 900812294652502150) (lf 3391773) (lf 7305658333195195957270) (lf 900812294652502150)) (node (lf 22542605918217) (lf 16912769102) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559213) (lf 138551351427118) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 7305577260705321746440) (lf 1728715) (lf 1728715))) (node (node (lf 5436088333) (lf 3408201) (lf 936857579513495584) (lf 5436088333)) (node (lf 90671650296583557193433100) (lf 1008922874964770840) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 15033958478) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834835) (lf 107212584894488) (lf 7305793449980110340134) (lf 100615582834835)) (node (lf 106114751783081) (lf 7527028273677414498334) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323589) (lf 675618017685717006) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 8560226075896518934540) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 10000375941) (lf 1139544861982818492) (lf 936830091722489876) (lf 10000375941)) (node (lf 2214830105) (lf 123156979802158) (lf 9076861042636729712710) (lf 2214830105)) (node (lf 3825655849) (lf 1008922876038512680) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248672326) (lf 891820488761327684) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 1946263557) (lf 3326245) (lf 9076689879462610255894) (lf 1946263557)) (node (lf 57727649128457) (lf 7379409281792660979736) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575583) (lf 918839889180065844) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 792708304429383688) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161191059) (lf 3473749) (lf 1108015258624950304) (lf 14161191059)) (node (lf 130304812884133) (lf 864783497901178908) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101424440460528091144) (lf 123158993158220) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 639588115048153100) (lf 16040927463) (lf 16040927463))) (node (node (lf 1253401) (lf 105564056289308) (lf 7305739412282139934768) (lf 1253401)) (node (lf 31339638579237) (lf 1008905283181117470) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 792718756500865044) (lf 61028331806735) (lf 61028331806735)) (node (lf 909393) (lf 792711602964267022) (lf 909393) (lf 909393)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 7231952420594004721684) (lf 9597689991)) (node (lf 99517145063557) (lf 138550679461942) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288604825) (lf 105564659630124) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798001593970114710) (lf 1071986464089030764) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7527046286980775231620) (lf 3408175) (lf 1098968476816801824) (lf 7527046286980775231620)) (node (lf 128104984289445) (lf 783709903281045528) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 1135023666410192948) (lf 565315) (lf 565315)) (node (lf 827427) (lf 8781388844198808289288) (lf 827427) (lf 827427))) (node (node (lf 99516339626131) (lf 3342691) (lf 9002803831672416895012) (lf 99516339626131)) (node (lf 91277957943850287122169870) (lf 1008905283046899740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012101) (lf 698140414741495816) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 747674506507845644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893333) (lf 756694358199435294) (lf 8707800048277673082928) (lf 10268893333)) (node (lf 134702322573461) (lf 1008918477320847390) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1062934734277804054) (lf 5436448841) (lf 5436448841)) (node (lf 111830139851395719213236274) (lf 8560027918612425900046) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1204357) (lf 1135041811574325428) (lf 8707745986390446866446) (lf 1204357)) (node (lf 85837127537679366701088780) (lf 105564391890984) (lf 8707908139066776682552) (lf 85837127537679366701088780)) (node (lf 65424633159703) (lf 783718699374067752) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 792723704772952100) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 828744798566613014) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 954873077803057219) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564851) (lf 1008905284254859310) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 7231763262812585050120) (lf 778323) (lf 778323))) (node (node (lf 3288457229) (lf 3350935) (lf 936849882931986464) (lf 3288457229)) (node (lf 15772016811) (lf 138551351246872) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 109964048318536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181))) (node (node (lf 30238650343447) (lf 810737553325326360) (lf 9076843009546522525732) (lf 30238650343447)) (node (lf 8781505959233624260750) (lf 963856087936253980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 792718755963994124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 7674638245168773726220) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 2483101701) (lf 7986815033) (lf 675621310113693716) (lf 2483101701)) (node (lf 86441664369572614550798350) (lf 918841537910636588) (lf 9003056050843736145988) (lf 86441664369572614550798350)) (node (lf 135801968320663) (lf 123158188589096) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482325) (lf 828759098861748272) (lf 16443482325) (lf 16443482325))) (node (node (lf 5033287691) (lf 3522845) (lf 8560081966206000955414) (lf 5033287691)) (node (lf 57727649128487) (lf 138552827101251) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058205) (lf 1135019267960963118) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 8781316786604770230280) (lf 1810525) (lf 1810525))) (node (node (lf 5436219401) (lf 3391821) (lf 1098987168514752544) (lf 5436219401)) (node (lf 97318390292645) (lf 138553498730520) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 138552693751892) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 963877532842246168) (lf 9002893904764476096550) (lf 100615582834823)) (node (lf 105564995961004) (lf 1134999475677626398) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 747682759824424974) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 9003056020057410568204) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 13221666949) (lf 16510730430) (lf 1107966880112705556) (lf 13221666949)) (node (lf 1368227) (lf 105565197197364) (lf 9003056057440805912656) (lf 1368227)) (node (lf 3825639449) (lf 138553498861608) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248573974) (lf 1071964473856475204) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 42334217805837) (lf 3309863) (lf 9076734915458884042774) (lf 42334217805837)) (node (lf 97318121824421) (lf 6641584554839210524696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564855) (lf 123158188687412) (lf 1564855) (lf 1564855)) (node (lf 6376054815) (lf 936823494652723208) (lf 6376054815) (lf 6376054815))) (node (node (lf 1220629) (lf 3424599) (lf 6494001601647080685604) (lf 1220629)) (node (lf 8707655931444491223180) (lf 864785696924467228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 1135024767532449868) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 7674485122781442850828) (lf 16577847527) (lf 16577847527))) (node (node (lf 18143619768329) (lf 918841536836894748) (lf 9002839867066505691184) (lf 18143619768329)) (node (lf 64325255864357) (lf 1008906382692761630) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 1044920335634071572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315726417) (lf 936826793187606542) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 7674728321559367811092) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 112163071557699) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 833265998702641304) (lf 138551351410732) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101255881) (lf 1108015258960576620) (lf 15101255881) (lf 15101255881))) (node (node (lf 3154239499) (lf 3522863) (lf 891803990382395424) (lf 3154239499)) (node (lf 101716705222793) (lf 7379508360984463310872) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 918839889314283574) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 3375473) (lf 8560118002699601379364) (lf 117108525703317)) (node (lf 131403519221931) (lf 1135007172124917788) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399305) (lf 792718755695558664) (lf 14027399305) (lf 14027399305)) (node (lf 1049465172316979368) (lf 891789696731185164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094446217) (lf 783715955963707422) (lf 8707908134668730171440) (lf 101715094446217)) (node (lf 134702591025317) (lf 138549068939294) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027423944) (lf 91269867290656) (lf 14027423944) (lf 14027423944)) (node (lf 16577880275) (lf 6494001589552452780046) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1204359) (lf 16577880279) (lf 8560181040999756775438) (lf 1204359)) (node (lf 103914386137229) (lf 918826693899681832) (lf 9076861034940148318264) (lf 103914386137229)) (node (lf 93696104730989123407757334) (lf 7822230227550390878248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 936838892849070116) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001325701) (lf 3277079) (lf 1062931982679539734) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 112163272900684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1466523) (lf 1008906383766503470) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 9002650693891923230728) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5435940873) (lf 3293509) (lf 1098979471933243424) (lf 5435940873)) (node (lf 24741897609229) (lf 7896107267041817853976) (lf 24741897609229) (lf 24741897609229)) (node (lf 47833655336967) (lf 138551888445512) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832446984211) (lf 105563317362712) (lf 7674638259462424887334) (lf 47832446984211)) (node (lf 3288719401) (lf 1135023664799580188) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114897932) (lf 936833944040112140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 8560117989505461846028) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4630618117) (lf 860217) (lf 8559964871516177481748) (lf 4630618117)) (node (lf 855771350710796430) (lf 123158389948460) (lf 8560226107782356140102) (lf 855771350710796430)) (node (lf 9076626847213796245654) (lf 1008916278968647720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416725) (lf 1044931880975925296) (lf 16443416725) (lf 16443416725))) (node (node (lf 13624254603) (lf 3473695) (lf 8560117995003019984918) (lf 13624254603)) (node (lf 31339370061861) (lf 864776900562878488) (lf 31339370061861) (lf 31339370061861)) (node (lf 16980091037) (lf 1008922876441165870) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 6493929528659879837704) (lf 15101305045) (lf 15101305045))) (node (node (lf 10035389090458612383756) (lf 3359055) (lf 1071971067906097184) (lf 10035389090458612383756)) (node (lf 130303739125925) (lf 6715326497336932417564) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 1008918480139419720) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 8781695088973470040072) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488007) (lf 734173611149213724) (lf 8707800042780114944038) (lf 100615985488007)) (node (lf 3691421747) (lf 1135001674700914718) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 666610812324053006) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 8560027921910960783380) (lf 1543577607)) (node (lf 29140078370853) (lf 963869287243235380) (lf 9076861048134287851600) (lf 29140078370853)) (node (lf 101717107974313) (lf 864790096044785708) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967038151) (lf 1062958374113345606) (lf 14967038151) (lf 14967038151))) (node (node (lf 95118293049477) (lf 3424553) (lf 747687700647411744) (lf 95118293049477)) (node (lf 101716705222823) (lf 1008898685708599320) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691389105) (lf 7896107282434980642868) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 1107960283042938888) (lf 15101321375) (lf 15101321375))) (node (node (lf 46731190542357) (lf 3440987) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 1433647) (lf 1135001674566696988) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 16913268814) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927))) (node (node (lf 31338296188949) (lf 954852741669879836) (lf 9002893910262034235440) (lf 31338296188949)) (node (lf 93091568025198314593337380) (lf 105563720106014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 85222217744406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315529777) (lf 1098956382188863502) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 8707754996888236507156) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 117660629778499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499763) (lf 918828887218683948) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 6789032397843495747592) (lf 15101239449) (lf 15101239449))) (node (node (lf 43433863667727) (lf 3506485) (lf 1107976775717404704) (lf 43433863667727)) (node (lf 6789194545579406164104) (lf 1008905282778464280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 123158188703798) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887))) (node (node (lf 117108525670533) (lf 3539315) (lf 8560172045895129923620) (lf 117108525670533)) (node (lf 105015240155279) (lf 954868684588482588) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 936833943771676680) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1071933684510359564) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 107215269904414) (lf 9076861030542101807152) (lf 828746454143238280)) (node (lf 6936804533563976614036) (lf 1135024764445442078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 101163324604448) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 9002758783581515202574) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335435) (lf 16577650871) (lf 8707800029585975410702) (lf 1335435)) (node (lf 990895282651873420) (lf 783720904101576748) (lf 9002902928456405270596) (lf 990895282651873420)) (node (lf 135802102669491) (lf 7379517376979811090472) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308434414017740820) (lf 792724804284579878) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 756688309476966532) (lf 3473689) (lf 7231862349700968775702) (lf 756688309476966532)) (node (lf 8486322024707295297670) (lf 116561319460942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4094074925) (lf 105564793847854) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 6124985639985762959368) (lf 1810587) (lf 1810587))) (node (node (lf 2214699017) (lf 3260743) (lf 1044942872669356064) (lf 2214699017)) (node (lf 59926672416805) (lf 1135019266484568088) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 123158994092108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 9076680864566774104072) (lf 16443580645) (lf 16443580645))) (node (node (lf 84023517546408279848181778) (lf 900827138058944536) (lf 7305739406784581795878) (lf 84023517546408279848181778)) (node (lf 401453) (lf 6346436652957855711262) (lf 401453) (lf 401453)) (node (lf 130305886871749) (lf 1098963530625744908) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 7674737324360576057356) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 9463472261) (lf 139104597410012) (lf 792714901499150356) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 105564794544174) (lf 9076734941847163109446) (lf 8191210140077751713934)) (node (lf 31339772813353) (lf 954855485617061928) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 1107982275759226928) (lf 1761367) (lf 1761367))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 8707745990788493377558) (lf 7453250302387237781643)) (node (lf 57728185999397) (lf 1134992878205108248) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309023) (lf 864791196093300788) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 8559964864919107715080) (lf 14832804045) (lf 14832804045))) (node (node (lf 1543675923) (lf 3539279) (lf 1071984262045827104) (lf 1543675923)) (node (lf 130304007577765) (lf 1008893188418813980) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1008922878185996360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 9003074032256896827400) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551489900690) (lf 878296495806578716) (lf 9003056034351061729318) (lf 7896026205551489900690)) (node (lf 12282388627) (lf 1135002774212558878) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 1071941932995690510) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976881) (lf 675618011578810382) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 7305703368091958116372) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 138550545244212) (lf 9076870070726705397868) (lf 88255274414894044026257412)) (node (lf 101717107875993) (lf 1135006073687015468) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430036119) (lf 1071971070926241872) (lf 14430036119) (lf 14430036119))) (node (node (lf 774704907278172292) (lf 3440941) (lf 891802890870751264) (lf 774704907278172292)) (node (lf 128105521160359) (lf 1008900884731887640) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624304824) (lf 1135019268363616308) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321425) (lf 7305649318299359805448) (lf 15101321425) (lf 15101321425))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 7231916400593078714404) (lf 83418980732527781374738436)) (node (lf 34637770711055) (lf 1135002774078341148) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 129752774959212) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 675616912067182604) (lf 860233) (lf 860233))) (node (node (lf 10330428900450345598984) (lf 123158389817372) (lf 8707755012281399296048) (lf 10330428900450345598984)) (node (lf 101716973740181) (lf 138551351296030) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 882790749182656534) (lf 5436465229) (lf 5436465229)) (node (lf 663601) (lf 6789140487533087719438) (lf 663601) (lf 663601)))) (node (node (node (lf 1677795335) (lf 3375377) (lf 8707908119275567382548) (lf 1677795335)) (node (lf 88858040197222780681601030) (lf 15033983168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1007679) (lf 123156845674540) (lf 1007679) (lf 1007679)) (node (lf 123159665344664) (lf 8559919828922833928200) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 783713206178758790) (lf 3424567) (lf 936845484885409824) (lf 783713206178758790)) (node (lf 8560118009301034123400) (lf 1008906382290108440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 1135017069474545718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 9002902910864219226148) (lf 7822122132367603810436)) (node (lf 131403384971407) (lf 7527172387765978988572) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 1098963530357309448) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 6789140486433576091660) (lf 16040943787) (lf 16040943787))) (node (node (lf 221203) (lf 89620801503262) (lf 9002893914660080746552) (lf 221203)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 127553751547936) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 7674638246268285353998) (lf 139104664461493) (lf 139104664461493)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135041812513849524) (lf 7674674275065304383502) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 774711505823563816) (lf 8560226100085774745656) (lf 1286173)) (node (lf 65424767508519) (lf 1135001675372003368) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 135250333057056) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 4899151881) (lf 3522833) (lf 738672804677025814) (lf 4899151881)) (node (lf 100617059377319) (lf 109962102161480) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548467) (lf 1135024765384966188) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 6124958618387998687240) (lf 761939) (lf 761939))) (node (node (lf 783713206178758790) (lf 3473723) (lf 1107982273275625504) (lf 783713206178758790)) (node (lf 11611234443) (lf 954868684320047128) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 1135024766056054838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7231952413996934955016) (lf 1876069) (lf 1876069))) (node (node (lf 1237015) (lf 702645109250031640) (lf 9076734923155465437220) (lf 1237015)) (node (lf 7010555477762724118670) (lf 918820091125661724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 85221546655756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 6789194529629104635916) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1089541) (lf 7986913337) (lf 9003056021156922195982) (lf 1089541)) (node (lf 86440483642843358226989070) (lf 900814494413422636) (lf 9002947964452679057476) (lf 86440483642843358226989070)) (node (lf 135802102669479) (lf 918839888374759464) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1044926383417786406) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 900812294652502148) (lf 3440925) (lf 7231916392896497319958) (lf 900812294652502148)) (node (lf 57727112241189) (lf 16912072771) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559197) (lf 900815588220796974) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 7674512142180183867400) (lf 1728667) (lf 1728667))) (node (node (lf 5436219405) (lf 3424585) (lf 1044943972181000224) (lf 5436219405)) (node (lf 90673421184014633310388236) (lf 1135023664531144728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035937878814244998) (lf 16913006670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 9076689871766028861448) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 954852741401444376) (lf 7674728331454972461094) (lf 87421443301511)) (node (lf 106114751766697) (lf 756691604051656734) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 85221680873486) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8707800028486463782924) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074117765) (lf 16577847519) (lf 1044916484389994516) (lf 11074117765)) (node (lf 303139) (lf 123158389964846) (lf 9076897071433748742214) (lf 303139)) (node (lf 3825655833) (lf 1135023665604886568) (lf 3825655833) (lf 3825655833)) (node (lf 12617996332616565440534) (lf 936856485035114564) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 3020136461) (lf 3162407) (lf 8560226081394077073430) (lf 3020136461)) (node (lf 57728185999369) (lf 711652309242986520) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581247) (lf 105565196501044) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 828737101985218568) (lf 16980353181) (lf 16980353181))) (node (node (lf 12013723795) (lf 3539285) (lf 1099009158747635744) (lf 12013723795)) (node (lf 130303739076749) (lf 7822176177757792567324) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077023240) (lf 138552155947084) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375))) (node (node (lf 18143619768341) (lf 105563585798172) (lf 7674674293757002055728) (lf 18143619768341)) (node (lf 29140480991253) (lf 1135006072747491358) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197556295) (lf 882790749048438804) (lf 61028197556295) (lf 61028197556295)) (node (lf 909361) (lf 828740400520101902) (lf 909361) (lf 909361)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 7305739396888977145876) (lf 10134560903)) (node (lf 125906229469349) (lf 109964049014856) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084382990303170461848) (lf 954868685662224428) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101255893) (lf 1099008061853302892) (lf 15101255893) (lf 15101255893))) (node (node (lf 918828892453707908) (lf 3440943) (lf 1107975676205760544) (lf 918828892453707908)) (node (lf 101716168319113) (lf 1008901984243531800) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 1135024765921837108) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9002749773083725561864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670547) (lf 3424615) (lf 9076590807967389319204) (lf 117108525670547)) (node (lf 91277957943850287122137102) (lf 1135006072613273628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490495625) (lf 85221278220296) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542600) (lf 792710503452639244) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 101715094462601) (lf 878294296917508126) (lf 8781587024572645507120) (lf 101715094462601)) (node (lf 103916265447589) (lf 1135019266887221278) (lf 103916265447589) (lf 103916265447589)) (node (lf 663629) (lf 1071941933532561430) (lf 663629) (lf 663629)) (node (lf 16577896691) (lf 8781388847497343172622) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 2023543) (lf 9002893891570336563214) (lf 1335429)) (node (lf 85837127663781805736280084) (lf 107215269986344) (lf 9003056044246666379320) (lf 85837127663781805736280084)) (node (lf 93696104730989123407855654) (lf 1008901985317273640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 828752501791981604) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 92919001325703) (lf 3293461) (lf 882787994900365334) (lf 92919001325703)) (node (lf 127005875314855) (lf 138551887462467) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564843) (lf 1135006073821233198) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 7674485120582419595272) (lf 778315) (lf 778315))) (node (node (lf 5435940877) (lf 3547567) (lf 1044936275599491104) (lf 5435940877)) (node (lf 8633859947400709554314) (lf 7527172385566955733016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 954873085050912840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8707691939896383438856) (lf 7047258149) (lf 7047258149))) (node (node (lf 47830836387863) (lf 810731500307120152) (lf 9076861023945032040484) (lf 47830836387863)) (node (lf 1450033) (lf 123155771932700) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 828747552983023628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 8560081960708442816524) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 4630585349) (lf 958569) (lf 6493929535256949604372) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 94568939372588) (lf 9076843027138708570180) (lf 86441664369572064459407374)) (node (lf 7010591510958326464662) (lf 138551351377960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 882802294390292528) (lf 14832803989) (lf 14832803989))) (node (node (lf 80396297311661228071944203) (lf 3359007) (lf 8707655918795945803798) (lf 80396297311661228071944203)) (node (lf 31338833174537) (lf 16913268899) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091061) (lf 954858784151945262) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9002677715489687502856) (lf 6241820749) (lf 6241820749))) (node (node (lf 5436219425) (lf 3440973) (lf 1107994367903711264) (lf 5436219425)) (node (lf 97318390292621) (lf 6198817663272125448220) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 123159665180758) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118209782161559) (lf 123158389784600) (lf 7674737338654227218470) (lf 118209782161559)) (node (lf 105564995961000) (lf 864785697058684958) (lf 105564995961000) (lf 105564995961000)) (node (lf 130305886822541) (lf 792718756098211854) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 9076842996352382992396) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 13221798021) (lf 16510599358) (lf 6125057704176870785044) (lf 13221798021)) (node (lf 1400995) (lf 98966985883700) (lf 9076843033735778336848) (lf 1400995)) (node (lf 3825541145) (lf 864786797509853228) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 1098986071620747332) (lf 14430134471) (lf 14430134471))) (node (node (lf 95118293049483) (lf 3326247) (lf 8707908120375079010326) (lf 95118293049483)) (node (lf 101716168335525) (lf 6715371531134182948888) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 138551351476276) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1044909887320227848) (lf 6375989279) (lf 6375989279))) (node (node (lf 15944596496403) (lf 3473751) (lf 6789149506826970382372) (lf 15944596496403)) (node (lf 8707709976289488486540) (lf 7379472334386467536924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 138553499156556) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 8707502790911056789516) (lf 16040911047) (lf 16040911047))) (node (node (lf 31338296188951) (lf 89620667285532) (lf 7305793455477668479024) (lf 31338296188951)) (node (lf 64325255864341) (lf 1135007172259135518) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 1062934734143586324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315726385) (lf 1044913185855111182) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 9076680871163843870740) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 12885540931) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 864792845495894168) (lf 7527172396562072010796) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101255833) (lf 5239505895649074839560) (lf 15101255833) (lf 15101255833))) (node (node (lf 3154370575) (lf 3391797) (lf 936839987327189024) (lf 3154370575)) (node (lf 128105521225897) (lf 7527082313574408159256) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630403) (lf 105565330718774) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 3457393) (lf 8707691955289546227748) (lf 99516071190661)) (node (lf 105015240155303) (lf 900825489059938332) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 828747552714588168) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541313192) (lf 936825693675978764) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10268876937) (lf 810737553727979550) (lf 8781695110963702595632) (lf 10268876937)) (node (lf 134702591025301) (lf 1008922875367424030) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097868) (lf 96767425511456) (lf 15034097868) (lf 15034097868)) (node (lf 16577880243) (lf 6789149494732342476814) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335431) (lf 16577880247) (lf 9002902898769591320590) (lf 1335431)) (node (lf 846763051944411276) (lf 123156577935400) (lf 7674737355146901635140) (lf 846763051944411276)) (node (lf 93696104730988573316399126) (lf 1008905283852206120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879364) (lf 1044925283906158628) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 110511187370117) (lf 3375385) (lf 1098960780235374614) (lf 110511187370117)) (node (lf 8486322024707362447522) (lf 954875276826345539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1400987) (lf 1135007173332877358) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 5534689829625983565832) (lf 1827037) (lf 1827037))) (node (node (lf 3288604687) (lf 3342661) (lf 1107986671322202144) (lf 3288604687)) (node (lf 59926403964965) (lf 1008916277894905880) (lf 59926403964965) (lf 59926403964965)) (node (lf 98530627489893313900199942) (lf 112163071574092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447049751) (lf 107215269855256) (lf 8560081975002093977638) (lf 47832447049751)) (node (lf 3288719401) (lf 1008923974744850460) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 1044920335097200652) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 8707691942095406694412) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 2483200005) (lf 1693418338862825528) (lf 8707538824106122330132) (lf 2483200005)) (node (lf 999886538786652302) (lf 138550009159724) (lf 8707800060372300988486) (lf 999886538786652302)) (node (lf 9076653869361651826838) (lf 1135017068535021608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1062946279485440048) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 11476787339) (lf 3490079) (lf 7305793441184017317910) (lf 11476787339)) (node (lf 26940786647049) (lf 7379400274593406222360) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808193998979228) (lf 1135023666007539758) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 6789077433839769534472) (lf 15101305037) (lf 15101305037))) (node (node (lf 10035389090458612383752) (lf 3408207) (lf 1098992666072973344) (lf 10035389090458612383752)) (node (lf 130303739125901) (lf 864778000342958108) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 963880277192065096) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782210711) (lf 756694358065217564) (lf 8781587019075087368230) (lf 118209782210711)) (node (lf 12282405043) (lf 864786796570329118) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 6051198666989325418510) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 6494001592850987663380) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 123157383241780) (lf 8781713156148537688168) (lf 88255274414894044227608610)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577716439) (lf 1071965573368102982) (lf 16577716439) (lf 16577716439))) (node (node (lf 112710479093893) (lf 3457321) (lf 792723697592205344) (lf 112710479093893)) (node (lf 97318121824393) (lf 1134999475274973208) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 1008916279773954100) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 6125057697579801018376) (lf 1827031) (lf 1827031))) (node (node (lf 46732801155093) (lf 3473755) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 26941189316623) (lf 864786796436111388) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 138553499222100) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8559955859918876213260) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 954848888547205148) (lf 9076680886557006659632) (lf 31337759285257)) (node (lf 93091568025198314593337364) (lf 954868684722700318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 738675561106538518) (lf 1712209) (lf 1712209)) (node (lf 860241) (lf 1107963581577822222) (lf 860241) (lf 860241)))) (node (node (node (lf 13356032135) (lf 3391755) (lf 9076689878363098628116) (lf 13356032135)) (node (lf 1368103) (lf 15033958435) (lf 1368103) (lf 1368103)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 14295834777) (lf 7231754255613330292744) (lf 14295834777) (lf 14295834777))) (node (node (lf 81605370723245044522893318) (lf 3522869) (lf 828759092217905184) (lf 81605370723245044522893318)) (node (lf 8560118009301034123428) (lf 1135006072344838168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 138551351492662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6789194527430081380360) (lf 1892547) (lf 1892547))) (node (node (lf 117110136348821) (lf 3252619) (lf 7674737337554715590692) (lf 117110136348821)) (node (lf 131403519221903) (lf 963875883843239964) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 1044920334828765192) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1098955282677235724) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 900809546275553310) (lf 7305793459875714990136) (lf 1269787)) (node (lf 9002857885867424759972) (lf 138553498779678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 107762541953056) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 6789194530728616263694) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1597579) (lf 135805189939383) (lf 8781587005880947834894) (lf 1597579)) (node (lf 8117414155484147122316) (lf 878297596391964716) (lf 9076689904751377694788) (lf 8117414155484147122316)) (node (lf 105015777091751) (lf 819747496393097256) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 828753601303609382) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 900803497552822404) (lf 3490073) (lf 7305649325995941199894) (lf 900803497552822404)) (node (lf 1384489) (lf 117653516173347) (lf 1384489) (lf 1384489)) (node (lf 4094074909) (lf 954868685796442158) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 6493920521460625080328) (lf 1827027) (lf 1827027))) (node (node (lf 3288440841) (lf 3293511) (lf 1062957271447273504) (lf 3288440841)) (node (lf 59926672416781) (lf 963853888912998424) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 138552156880972) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 918823944382414872) (lf 7674674288259443916838) (lf 84023517546404981246148614)) (node (lf 401449) (lf 6641584558137745408030) (lf 401449) (lf 401449)) (node (lf 112713566560397) (lf 698139315632504846) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 8560181039900245147660) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 10000343173) (lf 139104597409980) (lf 828743699054985236) (lf 10000343173)) (node (lf 18144022470681) (lf 105564793757742) (lf 8707908146763358076998) (lf 18144022470681)) (node (lf 31339772813337) (lf 963862685006020648) (lf 31339772813337) (lf 31339772813337)) (node (lf 47834326425623) (lf 882806692436803640) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1155085) (lf 3227941) (lf 9076680872263355498518) (lf 1155085)) (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228243487) (lf 1008906384169156660) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 8707538817509052563464) (lf 16980353237) (lf 16980353237))) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 1099005860212703264) (lf 82814444134824463330082835)) (node (lf 103915728511117) (lf 1134993977985187868) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 1135023667752370248) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 9076861008551869251592) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026202252887867526) (lf 783715955829489692) (lf 9076843010646034153510) (lf 7896026202252887867526)) (node (lf 16308953267) (lf 6715425577628246376478) (lf 16308953267) (lf 16308953267)) (node (lf 52232238784583) (lf 698140415546802196) (lf 52232238784583) (lf 52232238784583)) (node (lf 909417) (lf 6051207674188580175886) (lf 909417) (lf 909417)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 7674638249566820237332) (lf 2617434119)) (node (lf 99517413531813) (lf 105565331415094) (lf 9076897092324469669996) (lf 99517413531813)) (node (lf 106115288703145) (lf 1008906383632285740) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577650839) (lf 1062977065811017832) (lf 16577650839) (lf 16577650839))) (node (node (lf 918820095354028164) (lf 3457325) (lf 936838887815544864) (lf 918820095354028164)) (node (lf 128104447402121) (lf 1135001674298261528) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115624304816) (lf 123157382545460) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101305041) (lf 7674584199774221926408) (lf 15101305041) (lf 15101305041))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 7305703376888051138596) (lf 83418980840614172431630340)) (node (lf 61026049777679) (lf 864790094971043868) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 698134917183275016) (lf 14027399365) (lf 14027399365)) (node (lf 860201) (lf 6051207673089068548108) (lf 860201) (lf 860201))) (node (node (lf 10330428900450345582600) (lf 138549405122588) (lf 9002902917461288992816) (lf 10330428900450345582600)) (node (lf 134702591025331) (lf 900806792127774750) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 891797948437413910) (lf 5436465225) (lf 5436465225)) (node (lf 13577299093589848621104) (lf 7231862345302922264590) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 2751537159) (lf 3408145) (lf 9003056024455457079316) (lf 2751537159)) (node (lf 88859811120685952419553314) (lf 16913006755) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 417835) (lf 138550008463404) (lf 417835) (lf 417835)) (node (lf 117661972889752) (lf 8707493781512778776584) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 86871016292486) (lf 3473719) (lf 1044931877552914464) (lf 86871016292486)) (node (lf 8560118009301034107016) (lf 1135007171856482328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 1008918478931460150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 8560226089090658467876) (lf 7822230220957885309074)) (node (lf 105015105872015) (lf 900805692616146972) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 1107970729612066824) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 7305649320498383061004) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286299) (lf 86866653634590) (lf 9076680890955053170744) (lf 1286299)) (node (lf 9002857885867424645268) (lf 7527046293573482151976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 129752774836256) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 8560081961807954444302) (lf 139104664330421) (lf 139104664330421)))))) (node (node (node (node (node (lf 1106053) (lf 1103514964915290292) (lf 7305793436785970806798) (lf 1106053)) (node (lf 18143888187405) (lf 878296496611885096) (lf 8707800052675719594040) (lf 18143888187405)) (node (lf 30239992635415) (lf 864786797241417768) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 135248185573408) (lf 1744981) (lf 1744981))) (node (node (lf 4899282953) (lf 3358995) (lf 747680004065984534) (lf 4899282953)) (node (lf 96218610196615) (lf 109956397858883) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548459) (lf 138553498894380) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 6493893499862860808200) (lf 761931) (lf 761931))) (node (node (lf 1006739465) (lf 3506491) (lf 882806686598234144) (lf 1006739465)) (node (lf 15772000427) (lf 963875883574804504) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 138553498976310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 7305739390291907379208) (lf 7315726437) (lf 7315726437))) (node (node (lf 30238247673875) (lf 756694357796782104) (lf 8707908128071660404772) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 1008918477186629660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 738675560435449868) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 7231916387398939181068) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 872488965) (lf 974953) (lf 9076842997451894620174) (lf 872488965)) (node (lf 86441664234464075638292494) (lf 900814488306475052) (lf 9076734940747651481668) (lf 86441664234464075638292494)) (node (lf 135802102669463) (lf 105564391194664) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 1062940781927301158) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 1138699) (lf 3473693) (lf 7305703369191469744150) (lf 1138699)) (node (lf 31339370061863) (lf 138552693514324) (lf 31339370061863) (lf 31339370061863)) (node (lf 16980123837) (lf 1135017068937674798) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 8559955857719852957704) (lf 1663131) (lf 1663131))) (node (node (lf 3288604681) (lf 3457353) (lf 1062958370958917664) (lf 3288604681)) (node (lf 90673421238059478307651596) (lf 1008923974476415000) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 963886881375436884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 954846689523949592) (lf 8560172046994641551398) (lf 100615985504407)) (node (lf 864788446912544936) (lf 7895963155152276619294) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323533) (lf 78073580224526) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 9002947933666353479692) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 13221601413) (lf 16577847487) (lf 1062930883167911956) (lf 13221601413)) (node (lf 319523) (lf 138550143377454) (lf 8707908152260916215888) (lf 319523)) (node (lf 31339638497305) (lf 1008923975550156840) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104422856248672278) (lf 1044942876092203076) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 5167620109) (lf 3211559) (lf 8707800033984021921814) (lf 5167620109)) (node (lf 89464347826477860678582280) (lf 1008893188150378520) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819292335) (lf 954868686199095348) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 882780298318970888) (lf 1826911) (lf 1826911))) (node (node (lf 14161207443) (lf 3359063) (lf 1108016358136594464) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 1008898685977034780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532530700077006856) (lf 1008922878454431820) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257863) (lf 6493893502061884063756) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745439023113) (lf 107215269888028) (lf 8560118009296671146032) (lf 13745439023113)) (node (lf 33538930286629) (lf 864791194616905758) (lf 33538930286629) (lf 33538930286629)) (node (lf 61029271330887) (lf 891797948303196180) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449747505) (lf 882783596853854222) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 8560117993903508357140) (lf 11208302727)) (node (lf 99517413499013) (lf 109964048269379) (lf 99517413499013) (lf 99517413499013)) (node (lf 864792845495992488) (lf 963875884916981804) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14430150857) (lf 1108015258624950299) (lf 14430150857) (lf 14430150857))) (node (node (lf 1171471) (lf 3457327) (lf 792724797103849504) (lf 1171471)) (node (lf 128105521160357) (lf 1135002773809905688) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 138553498959924) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3244397) (lf 7305739405685070168100) (lf 86321931657349)) (node (lf 97318524510375) (lf 864791194482688028) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 738675560167014408) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542568) (lf 828739301008474124) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268893321) (lf 774708756708950046) (lf 9002947953457562779696) (lf 10268893321)) (node (lf 103916265447573) (lf 963857187447881758) (lf 103916265447573) (lf 103916265447573)) (node (lf 663625) (lf 1098963531296833558) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 9002749776382260445198) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1597573) (lf 7986798647) (lf 9076680867865308987406) (lf 1597573)) (node (lf 85837127663781805736280076) (lf 900812295390167080) (lf 9076843020541638803512) (lf 85837127663781805736280076)) (node (lf 93696104730989123407855638) (lf 864790095776350248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 882795697320525860) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 110511187370119) (lf 3162391) (lf 891795194289324054) (lf 110511187370119)) (node (lf 100617059360903) (lf 138551888470088) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564827) (lf 864791195690647598) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 8559928836122088685576) (lf 1007711) (lf 1007711))) (node (node (lf 2214715401) (lf 3178821) (lf 1062950674377408544) (lf 2214715401)) (node (lf 1417261) (lf 900803493592891416) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 963880284305670216) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 6789194543922755797030) (lf 47832447000599)) (node (lf 3288719405) (lf 138548934721564) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 882790748511567884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 8707655913298387664908) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 1409392645) (lf 958521) (lf 6789077440436839301140) (lf 1409392645)) (node (lf 105014031999119) (lf 107213927071788) (lf 8781713136357328388164) (lf 105014031999119)) (node (lf 9076653869361651925158) (lf 900812289685913640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 891809493645049904) (lf 16443416773) (lf 16443416773))) (node (node (lf 9597722763) (lf 3408159) (lf 7231952421693516349462) (lf 9597722763)) (node (lf 57728185999399) (lf 5829873772398985314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 12684992669) (lf 123156979892270) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 675614713043927048) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035244966473235529736) (lf 3457357) (lf 1044949469739221024) (lf 10035244966473235529736)) (node (lf 130304007577771) (lf 6346391615862070296604) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 138552827969622) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 9076734907762302648328) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488019) (lf 138549405089816) (lf 9002902911963730853926) (lf 100615985488019)) (node (lf 105564995944616) (lf 7527046288075924013086) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707854109071898132676) (lf 828747553117241358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 9003074034455920082956) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1105927) (lf 15973728446) (lf 6493992585651732906004) (lf 1105927)) (node (lf 1466531) (lf 98961281540148) (lf 8781713142954398154832) (lf 1466531)) (node (lf 11511025036863824265240) (lf 1008901985585709100) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16577650899) (lf 936857584546742342) (lf 16577650899) (lf 16577650899))) (node (node (lf 112710479093899) (lf 3375401) (lf 9076843001849941131286) (lf 112710479093899)) (node (lf 92919941079177) (lf 864783497632743448) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564847) (lf 900818886755680308) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1062924286098145288) (lf 15101321431) (lf 15101321431))) (node (node (lf 46732801122323) (lf 3539287) (lf 7305658340891777351716) (lf 46732801122323)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 138552692867150) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 666609712812425228) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301641) (lf 85767142006812) (lf 7674728336952530599984) (lf 31337759301641)) (node (lf 64324987297813) (lf 900825489194156062) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 1071941933398343700) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 893009) (lf 1062927584633028622) (lf 893009) (lf 893009)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 13087801422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864792845361676440) (lf 1008916279237083180) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14430052505) (lf 630578716770140168) (lf 14430052505) (lf 14430052505))) (node (node (lf 5301854223) (lf 3424565) (lf 1044926379994693664) (lf 5301854223)) (node (lf 128104984289417) (lf 810731501045317656) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663171) (lf 954868686333313078) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 117110136316053) (lf 3482023) (lf 7305793448880598712356) (lf 117110136316053)) (node (lf 97318524477583) (lf 918839887569453084) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 882790748243132424) (lf 15638012041) (lf 15638012041)) (node (lf 128108407095464) (lf 1044912086343483404) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12416393365) (lf 105564056305694) (lf 9076843016143592292400) (lf 12416393365)) (node (lf 103915996881045) (lf 1135023664933797918) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097864) (lf 101158828113947) (lf 15034097864) (lf 15034097864)) (node (lf 1108019665060905138) (lf 7674593210272011567118) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1597575) (lf 16577781975) (lf 9076689875064563744782) (lf 1597575)) (node (lf 990878240020267148) (lf 123158389915688) (lf 8560181070686570725444) (lf 990878240020267148)) (node (lf 101717107957927) (lf 1135006073418580008) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200348022960848916) (lf 1062939682415673380) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 110512261111941) (lf 3408153) (lf 1107967979624333334) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 138552155930691) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 855787295240175770) (lf 900825490267897902) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 666607513789169672) (lf 1810643) (lf 1810643))) (node (node (lf 5436088335) (lf 3162439) (lf 891820483057057824) (lf 5436088335)) (node (lf 33538393350181) (lf 1135017067461279768) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 954875284074168396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 84022336846697872777953286) (lf 900809545872900120) (lf 9002803832771928522790) (lf 84022336846697872777953286)) (node (lf 401455) (lf 1135024764311224348) (lf 401455) (lf 401455)) (node (lf 130306155323595) (lf 1062934733606715404) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 8560172032700990390284) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4630683653) (lf 1007731) (lf 738671705165398036) (lf 4630683653)) (node (lf 999903581552459926) (lf 138551552737324) (lf 8781587036667273412678) (lf 999903581552459926)) (node (lf 9076653868811560468630) (lf 1008918477991936040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1071953478740197424) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13624270987) (lf 3522847) (lf 7674728322658879438870) (lf 13624270987)) (node (lf 57727649128485) (lf 7822122132363240767512) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564735) (lf 1135024765519183918) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7231799291609604079624) (lf 16980386013) (lf 16980386013))) (node (node (lf 10035389090458612367368) (lf 3440975) (lf 1107999865461932064) (lf 10035389090458612367368)) (node (lf 103915728511141) (lf 7526983236581629083676) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 123158724722760) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 9076842994153359736840) (lf 7449927751) (lf 7449927751))) (node (node (lf 6715326495144419672198) (lf 878294296783290396) (lf 9002947947960004640806) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 783713201815928862) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1044920335231418382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 7305577264003856629774) (lf 909421) (lf 909421)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 6789194534027151147028) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 123158390014004) (lf 9003074085033454960744) (lf 88255274378863047984037892)) (node (lf 106115288719529) (lf 7822230229749414133804) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038103) (lf 1044949473161969744) (lf 14967038103) (lf 14967038103))) (node (node (lf 112711552835717) (lf 3375405) (lf 828752495148040224) (lf 112711552835717)) (node (lf 128104984289447) (lf 864785696656031768) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 1135017069340327988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967038111) (lf 6493992579054663139336) (lf 14967038111) (lf 14967038111))) (node (node (lf 46732801187861) (lf 3490139) (lf 9002758795676143108132) (lf 46732801187861)) (node (lf 61026184060967) (lf 783712102304301084) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 138553499238486) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 8707529812508821061644) (lf 1908841) (lf 1908841))) (node (node (lf 31338296188937) (lf 963859940924637212) (lf 7674737344151785357360) (lf 31338296188937)) (node (lf 93091568025198314593222676) (lf 963875883977457694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 747682760361295894) (lf 44535523156041) (lf 44535523156041)) (node (lf 860209) (lf 6125057700878335901710) (lf 860209) (lf 860209)))) (node (node (node (lf 7305658333200028598407) (lf 3457291) (lf 8707800032884510294036) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 15033958563) (lf 30239724216359) (lf 30239724216359)) (node (lf 516147) (lf 1008918478260371500) (lf 516147) (lf 516147)) (node (lf 15101141145) (lf 7305541231908302716936) (lf 15101141145) (lf 15101141145))) (node (node (lf 96217938911371) (lf 3359031) (lf 882802288551657504) (lf 96217938911371)) (node (lf 8560081976655523119240) (lf 864791194214252568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 55531042086981) (lf 900819986267308086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 7231916385199915925512) (lf 1892515) (lf 1892515))) (node (node (lf 117110136283269) (lf 3424633) (lf 8560181053094384680996) (lf 117110136283269)) (node (lf 96218744414351) (lf 123158188490780) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302214667) (lf 1062934733338279944) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1107962482066194444) (lf 15906726059) (lf 15906726059))) (node (node (lf 237595) (lf 900827138461597726) (lf 7674728341350577111096) (lf 237595)) (node (lf 9002857885867424759956) (lf 6420241649148895789096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 108862053597216) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 7231916388498450808846) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1335443) (lf 1112522164304265398) (lf 9002947934765865107470) (lf 1335443)) (node (lf 1302559) (lf 810742501865848876) (lf 8560226106682844512324) (lf 1302559)) (node (lf 105015777091735) (lf 1008906383363850280) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 882796796832153638) (lf 14295916741) (lf 14295916741))) (node (node (lf 900812293645844612) (lf 3522841) (lf 7674584207470803320854) (lf 900812293645844612)) (node (lf 26940786663461) (lf 117653516173379) (lf 26940786663461) (lf 26940786663461)) (node (lf 4094009373) (lf 963875885051199534) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 6789068426640514777096) (lf 1827019) (lf 1827019))) (node (node (lf 5435924489) (lf 3342663) (lf 1098986069003108384) (lf 5435924489)) (node (lf 59927477723173) (lf 123155503497240) (lf 59927477723173) (lf 59927477723173)) (node (lf 127007083520135) (lf 116561118134350) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546408279848181766) (lf 918817891968114712) (lf 8560118003799113007142) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 6715371534432717832222) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871693) (lf 675618011243266062) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 8707754992490189996044) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074084997) (lf 139104597278908) (lf 882786895388737556) (lf 11074084997)) (node (lf 2214846493) (lf 95668451000366) (lf 9003056051943247773766) (lf 2214846493)) (node (lf 3825655861) (lf 123156577239080) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1044936279022436408) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1946263563) (lf 3260709) (lf 7674737329858134196246) (lf 1946263563)) (node (lf 31339370061833) (lf 6420178589958019465240) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575607) (lf 1135007173735530548) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 738665108095631368) (lf 14832803997) (lf 14832803997))) (node (node (lf 10134659219) (lf 3391829) (lf 1108013059601661984) (lf 10134659219)) (node (lf 130304007577741) (lf 6346436651858344083484) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 1135024767264014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 9003083039456151584776) (lf 6912794663) (lf 6912794663))) (node (node (lf 7896026205551489900678) (lf 878297595318222876) (lf 9076861025044543668262) (lf 7896026205551489900678)) (node (lf 8929043885775664726162) (lf 864790095105261598) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 85222083526676) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449944145) (lf 738668406630514702) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 4764917767) (lf 3326211) (lf 8560081965106489327636) (lf 4764917767)) (node (lf 95119098552453) (lf 105565330628662) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288703129) (lf 900825490133680172) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 1071984265065775208) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 918828891447050372) (lf 3506477) (lf 1044925280483049504) (lf 918828891447050372)) (node (lf 101716705222821) (lf 864786796167675928) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115624272048) (lf 138550545334324) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 8560027915313891016712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657363) (lf 3162467) (lf 7674638258362913259556) (lf 86321931657363)) (node (lf 91276186993368266130636814) (lf 7379508363183486566428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 698136016694919176) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 8707538819708075819020) (lf 7047028777) (lf 7047028777))) (node (node (lf 84122774184073) (lf 138548934631452) (lf 9076689893756261417008) (lf 84122774184073)) (node (lf 99517816152213) (lf 1008916278297559070) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 936833944711200790) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 7305649321597894688782) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4899020805) (lf 3440913) (lf 9076843000750429503508) (lf 4899020805)) (node (lf 88859811084653856798556166) (lf 16913006659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1007659) (lf 1008922876306948140) (lf 1007659) (lf 1007659)) (node (lf 123159665246360) (lf 8781280757807751200776) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 95667109314694) (lf 3178809) (lf 1062946276330831904) (lf 95667109314694)) (node (lf 3154485291) (lf 900825488791502872) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 123157516763190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 8707655911099364409352) (lf 1990851) (lf 1990851))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 8707800041680603316260) (lf 7822230218758660702340)) (node (lf 131404458746023) (lf 7822320292945868685340) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 698136016963354636) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 7674584201973245181964) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302683) (lf 123158389833758) (lf 7674737348549831868472) (lf 1302683)) (node (lf 1499191) (lf 774711500119310376) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 130852286480416) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 9002803819577788989454) (lf 134705544077493) (lf 134705544077493)))))))
set_option maxRecDepth 524288 in
private def p41201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc1a753cd874a4f2e25193c9898a13729e3c3a509b92426240890d121123ee4bc88faa78b4f1455c823f158d4f16120824316754f0e584824117b14f061a48351060a037210dc1fd04354efe9df8ab3047e2b029dfc24104862cd29dec11502123e2a9ddc0af01b94ee610181fd01b94ede2fd87eea76b02bc07e53b3822e048c0968f46a76309341828022a75f49cc2318178a75b101414053ab8982135a9d4c3530f654e9e00a8702a74b1cfc9d1c4e50a2d4e8627280610a314e7e02a80611e454e762349066a7370ed424b5399822e3a3a9cbc04b02f54e564af886ca727051c3288604a7231224354538f85b21d3c0338296a71b25f44374fa782423e9a9c5c1251ee94e26009801901f94e1e1818384928325e44a0538589d61594020850aa7071d0c3b34977848a4b6412d486390c625da9c0c4e309f53d4e01880391ea54dfe4bd8916a6fb4df49bf90ef053e437a9bfc2b70556434a9bed0d521fa0a94873537b848640ea9bcc69b0d4e16c29bbc24504ad4dd608d8129024e3e2a817c1d10396075c8175373a6e6358c0e28d60a6e707440e58dbca6e31d0c3b2536f89c61c2c29c84faa6db0cbc24b47e78fce1aa29b5c303016a03ea9b4d369024a042c7e553699e8604647b653678ffa20fa9b2c4d1046d039636c84d1109d0386070800901c94a162649284a6c71b5440d884ca6c307e425d818b04514d7e0fc84bd01e608aa9aec7f90fea1c0a11bc1ff046d4d6e26286d1109a1d2c25386b710821dcc9a545938da24d622c7c58f0d0e164a9acc4c5109d4d5e36581f90482063411393558c8e4d4e96f88b0a6a32e641218b2aa69f2c241218b76a69b1b04420534b907e21043f281838e421c0a0bec17d0016060a270c249007e1ca41f582e504e1137e270848309bd0296052800701454d260258506a68f006400986d701f92166002885910ad4d163bc857ca68702cc2cc80de8a5301cc29452c387424b0a44cc979113114a627686610ea214a29a0c4cf10a14c6638e85048207014c02a805700a2013c08d811d02063f2484790f921d60dbc125933b224a4c643a9912d10564424169842305254c6699d912504964d0414d9109085620ac89652ed8e1a095a081c11d0236014c02a8051009e13b498c8dd31f76421c844836f0eaa040c29492ed0dae132411b5319823a046c08f805500a2013c98c90fb1f9643b41b7875526764bb49a0912f0856442c4159136a683092c9a0531389da4c4a9a0c2d308460a6299fc4cb10952236319867a90bb23040ac885d11194cf632c8526a677092c3a482d7052d4ce638d8766a66f1f94213881ea66b0ef424b53338d7616d2998c04b02fd4cbe1e69182a65b00640dc532b895a12c41395329827e06f298cc04f09da4c62993c4eb0492013401153258a9a4c52991c5a30bd54c864be8888a63f36ec354531d8e560134284491392b6244a45dc97d11754c6e3f2881ea633196c2a88522a62f154c98ac74726154c4e32d85510a4d4c460a08496918701241f8817e90c3196440f436d90c2230a05dc20301750d9e1b68367092d4c3e05b80fca61b13b4291530b89da1492984c74d260f1d541c352f989da4be2982d2d31b590f861f087290fd22022981c25f00454c063668c7aa5ff173497ec86511654bee14d874f0ea6214297cc7550a494bde3a98298a5eb092c14d526b8d7249aa0b9c4af043105960b9816500454bce181838884331afc10c52f189da14a2977c4ed0eaa14a296ec1fd25b94bb6125875505354bae35a85e90b614ba641987dca5b7129c26e497583fa4b6a499c9811265222e4b4888a92cf25d44b352e78d6e1ae45c452e58fca200247ac6b50b6121a643488f4a5c71adc2568840a5c325f448849478eaa0a6249cc981128d2196432893891b325fc46c52df90c6252a968c1fd25a14b7636192db894a086a96cc91312b6230296bc4a3256949b6361926ca5ab23bc4bc88a4a5a31b1496852d383fe080c07e52d18966086a967c7730f394b361d192c0a597165c35452c986060e1a963c7450ec91dbe181879704c20d223b6c76d0dce1dba962c39d01063b0a4b6c86512d94b0e25184d6a583118c26b52bf88be49c295ec49107154aee06a821aa57309341278496a56f1a1c44285d110d224ea95ac30306994ace462897b121d4ac62bd86a8a55f121c1c352ad89621e6442152ab80c6027c00480fca55301ac07e48a390ca2204099488392fe228a433c86711054a9e23490f4a54b09742548346a54703e411c52a1828e08da476c97f11d94a7e27784f10d514a761d983d4a5371f9440252998bea186294bc5f50c8d4a5606b8267069d4a4e1ec928ea5230ed4947c3030952125a93ac68324e94a36255928b82d24982435c86b128e191a944c21b042e12ac0bf4f859f0a046c77a528786c611f4207528583fe069c11b528385da0eb2940c71b0ec949fe393850aa4fb22e44afc97b118904060808011020523ae43488ea90ab21544af86e491cf25bc47348e19302238293dc13f004549e60ff8238a4ef018c07e48ad930222b245ac95d116949d634385d0a4e71174938c4a109ad49be2548348a4db07f406c926b895e086a454c867115149a60fb80c5041e499e0999265914625fc43e421983fa05ac10c52638df21bc40ff82370352069c40f526183fa086292fc5790b5d) (ReplayFast.packedGroup 6 0x207aa7bc0af1c26106c210832d075e135424b836901fd53d609d819ca9e70a74156916908da11bc1da82a922be384c210832d075d53c63d6829d04961d2414b94d92942457aa5ac557267a5094a5a54ef843e4ed23d6c7ad00aa01448a88fe129c6536aa1ccf7f02364372996c73d048e1d1c2058281118a25ec436808b039e45a42ab82ed284a52e23d6d32d22ea525c3d6918529624544a1c94eda9d6427aa1cc73d048e102c14088c512f621b4a1c54eb8e8e13b4a7554978e8e13b40169496a9d7155ca1154e99fc2538e1b7933aa89f1bd437b8022a65b015c3d6918529624544a6e909f289e1eb48c2805729624544a6e909f048e1cec70994d922be4374087811b1fc23dfc05794e50116070c0eb81d122d24144021944d027e4cb4a71891ca65b139428c932d0c7608bc07f81bd06d2539e20c8496a9cb091c43894e392b6232c13f94e186a603fa996c4e50a3218ec99680fca9bb1394205942f291a515ea2b891ca963536c99d94a186de51e67f0810f21b91eb6a6e94db0e8a51e438c876705da45a4a66915100aa1eb4a42805529411eb6437887310e225f4485895b12c2247c46587ad274952a62d68508a8f351e4a6e549b8b56167435454918e3a52a2a3cd49122a201548bf948528f2022c0e190dd03ae07440e5916920a2427ca58949aa9435204045547990e251e44ad83ff2941537e3099182a9235244a6ed175267b13b43a2855726795246125917f0e8a015ca6e8297053210942159169213e073ca4894850115524602b88731216247ca3b915f02223f841c087bb230151dea3b949123021cdc9d154dd85ae536e8af94d9824e4372a6bc6d5109d53561b4832f016a0c32a69c1e108d553463899182a99f1fa424b54cd85ae1d9aa65c82922d1532634f86dea98f1c6414e8766a98b1c6414e94c38e8a1d9aa60c24b05314c969929170a97f1d1ca5ec54d29771c743b554b99042460aa5bc63707da201aa5ad18310424612a59d05103a24372a58c427286e427aa57c3530e8e1c643b382ed22be0d5ca519180a95b091c02a93ad8e7a4eb2a55c7730f3d52a62a68764a94f109414c54a589c600b427e54a38ee61ecaa50c8cb29194ca60f09328a93f1d0c3d947ad8e7e091c13f835309ca1eb2a41c4eb2905521e3f294868f5b1d14a3f86f90fbe1b943d6949d8f664602a23d4470f35526e32e9328a9330c2c24b5497a2e21534292538da71a2442a4ac2470e7a102c14054938e8e13b42ab8524a92351dc1b791810b923f82a41c04b2905521e40386070c5e521aa47c82923095236123873f0501522e4179182a913181c318948789fa45c2a42c025005a00a482891710c6213ac38e94838ac6142aa40c1d721b951e63a29478a8ff1394123873f050214641ff863b103d51f61a98104a8f31cfc12384e510de21cc438897d1216256c4b0891f1196146413f863b06a651e2a3dc91d28ae09faa3cc81f0df21f7c3d986e50ee24602a3bc371267551d60f880a4a8e707c4a38c2eb014951be268946d8db208da9fbc24727ed51ae00380170e4e18bc28554698c6205ea196c33d065a125aa33d2e1123151964169182a8c7001c00994618c660fb40bf545f8f9245faa2ec8272309516e315863324c1516640f874b0b25515e4ad88caa8ab1a7c2d75453867e037c2bf85ad22e200b427d4707800e00443839452a8a30cfca285453a2fe1c2c19f917128a316b406f46518cae1944354544fa1ba00a4828813f005a45c42759433004a384c093810f22be3f840578023049e0934a268497045e0dcc9ec544d867a084c9f7544b86ae09faa24c2470e6a1b92a23c6f9100151161e6815ca8871ebc38154418782201a97cc07525f150fe271805f0a5e1904a179431a8620672a1ec1cd21b950ee393862f270949fe275927ea873022ca1bc1cb21b950d62059418a86700ac0138f7e8333139428c81992863504448d542f8e76190428c542d811650ae4ad8870a853079c03280a0886b1d440348526886710cc2458434a84f00ec9eb54258e361daaa0cc2472831508e32d8526a843002c00381b6a83f001c0dc541d848e0ab413f941ba72a022aa0cc73500ba0a02a0bc4ed0a415056123813b0392100c1409413833a2324a08c9691125503e178856f01490ff6037852482ef098c0bb83f987fa12141fc494780ea251aa06c6590a41502e2af871d0ec9502634a9407899621320dfc03b0136004406f41bb837e004c0dd5405a80a501c86f82b92219501e15e82c521ad50167668ec505763afaa01c249008a09aaa00c44d15d1202e09f8178900b202c37588048f47006406792888f431e8c37487a0a7ff15ac36f53fd8bd21ad42dc48dd92de23729fdc7f31a554fe610b813f25114fde462891704fe03c49d253f585fe0d8a9f9c72b04e54fc6215842705e9189631286a8a7df02bc06d53ed8fca200a11cc48909061b4c11c53eb88424fa620d8496a7cf264412089eea7cb131c21653e3827e06e29efc5e127bd4f86495897f12694f7e07887ab2039350e2f085e51a854f7626184daa77b03245c34257848a00c41908256a7674ecc9de8f4b02423fea9edc0af01fd4f6605780faa7af02bc06f53d5a572125c3f683bea7a71f944034adb95b609045d851e1a3c647943da91e0a7a3130c26e52a183fe4a84354429b8ea60a6a9e7c0ff060a)) (q (ReplayFast.packedGroup 6 0xa5c14c942522e21c64263918322fe5364050803d007641441fc8f7f287a0f342c481c915e2522457654d9a306427c7f091691c2607b486e823320a20fe411083cd09be2efaa65cfe10222457aa57d4cb2309520e3189482920326044808480a92352448b4549d8a16011c08e8f7ea92318bca575481a2be45f43a4824b22d201f4295944505ba1eb43b58297284a45c438c8377230645fca40803d007641441fc8f7f069650f41e68589063a315462b94898d7616e2a40c07d0a56027aa22d4d91db9023e09d944480fb01f404780691dba50c6037947888431d1ca48408f80fa45f40478421281f07c4a07539586d6125a210d17d084201f2447c6f10ecd1086a858edd213e50dc210465581b205ea210cae100ee427c8ba91510e7e091c272804f08424614320942f0816247448d895b12d2232c44982832902067a210d0dd1dba049c8af811b1efe4e54a428ae100ee427c447917522a21cfc04784e5009e001c0098e13084218ec32a8519123224744be895b1222232c0ac9051289a52240bf83db286211b42698497046e0da40805431848e0ffca5c845105060d4c1d3415989ca146448d8969112624644be8889027606640ce823f07fe05641e0846a88431d14447808f000e384ca18944d08420054008846b08da207c1ed84d30df20cb424b83690619108600a80110842106ca5c849706d20c34080877b01c950c6709949729724fbc9eb86c324c21354255846ea72b437476e808f05da049c8af488f9dba223c0359478911f45d457091511dba023c0278077213e070c272948503de4374828813b111e022c14e82a90236457c7bf9395230a1904a17840b28614e560f790510e8a4e54a4b86690cda19bc3b5943d1a75525e3a2881f0dd61d9a9cace1308b252e41d7488f83de4144a42909f03861cfc272886f10e621c4436897d1216256c4bd8911123e232c447942f0a32461431d8745272a525c1ff931b103e460c375876b0ac654148b8549782761cfc1238283032e52061a9947f843e0402a1ec71d0e36537c8b85395a13e1394439890b123e50bc8c287450e7e21c44ad88cb048e0a74176827f28fe457c1a983570df25272570d5011db9023e9ca808f00ce018c032909f22d215bca1e915122d2427c2018fe115f20294177915f06aa525c570408f811e02343b65395a2ea3b748b4804f272a01c403591511fc25214a40873f055a1394a0e808b06a60d7443988712302242c4ad8743123e232c28c93ad291a18ec8c283ff0f661be440f5395a90a45a4027909f272a54048a85395839e4e52a58c71929555226a589488aa23460ca87c3cd0c260572074c0e90009543639b85c92745542e0359509a8f23b72a83c6f90f655416389861309f9540e38d87e5100e200440f83b5095a0fca9cac2ad01164e54051550180da51e2051c403291901f68be807d1dba53f405154ff83da53be01e809c814701f476e917d0146503c8be807d1dba07c4051d4ef01460bbc8af94ff0ade0272a7fc03b1efe048486e40a38ade028aa77d1750ade53bc0f3909ea9df45a43b6805f03860a7416e82ef22a2457c123873f08060a044648969112607b486e9051022a048409d8fe11efe53bc0cb54fd89da1d1c2ad8524a9f7092c4a354f784423f82a79d05129e3071486e54ed89d6142aa74c6bf042d52ee37487b2a95f20948c15497a7ca131c2488384a8374f647f0533b8076027a996c48707094c9625f842d090a135a3d6c74905ba159ca5d46e392f6223a03ed17d267653b403e933b0dc61eb48b4808329d2454499e918500f6525c99694da8dc7506c99d874700fa1c14371829d29c91b8ea4b86e30dc253a48a88055011621c44ad88cb04fe52bc8bf870f264953a63a3870505b653962ab876aa83745a486e807d26765394a4b810f024e3f848af94e929c6022c8a8887112b6232ca6893ad213e506c8c254e5855a0afc8a894e522bd506ea4b874709da1b8c37086610a4e15348b8871323061f9440f83ff0856454402a941b050153963a387052999534637186e1298f100c14054a989d6011ca54533ba676070c03e8705290245a486e811b039607447bf909f20a204fca588043290605fc8b883ed29a152c6318863329a245c2a3bc65d084e06ea9fbc3ed0c66201a99dc07d267653648af94b122a24374087811b1fc23dfc1569169053a45d402b8e1328ee4614a7b909f03d24fdc3a194fb08da134c42554c586d2125a9fbc29d0e0a531c9fb5477853a1c143a294c527ef1dac8bf85630e1e45c299dd17529b6521402b807d0dc2022c9fb887322a2242c99d891f28ed4fde02b808b10da25ec9fb8fe129ca02bca1c54e980aa0144a749150a75b091c9d654b5820e3dfa3d6c1cf29d901f6a1c87ad053a01f43a394b4a973106c210832c80fb1eb4a7891510552457c1569169010601f414e90dd021e3f84a799175230a53dc84f8e1303d253f4236846b09aa134c9ed8369092e0f74a5c54fda2ea4614a7b909f1c2653ee20c841f065a4f6c1b4849729f313541d754f78e7e1394123840b0c8250bc48e891b12b625a446588930506067c1a9821f27b153ce3a282a922be0ab48b4829d1c2653dca7984d509a64f6c1ba836929f553ce154915f055a45a414e8e1329e6119c1d6837329f20ebaa7dc4970fda535c40f54f98e8a4a3c3b687ed0cde) (q (ReplayFast.packedGroup 6 0x4614a1786411232246c0cc897d12d2215c449819d07fe0a64149874f06de46047f085c9153a03a2285c24b291d0a0676e807d000214ac29e853722e245d42758281009e01540299151213e1d54a1142819dba01f4000853d22e213ac29b91750a560a04318804b0a161b9c39391830a421964a5742819dba01f4000853d22e214dc8ba852b0502196c27594ea85033b74828894700fa000429b91750a5651148af909f0276071c7bf863b0cb24614140819d112625a4464941925f245427bfc07d1dba000429b91750a7a45c4295943300de3dfc7f0543380fa3b74000853722ea14ac29e917109d6148aa06c75128193dfea2f81070e4652a47bf4947a2d23b74000852b00fa14f48b88537128e45d249fc97f127d251e275807d106220ac8c1918528d619643a8852690e30b4c4a347a78fce1aa40a386048c6b01d497746258c6a1892140c3ff0816454416994fa800301f414094df00010a06000944522be3b74a80828100aa532c1699150850301f4a2e828100021e9c84f80732a023b74213943d28650a0600087a7213e01cca808edd00fa21bc43894b312fa256c8a889111196091c39a828107fe4ca48288029290601cc994905100fa1d44330931b0a96460c8b8870912c3184c3efc4e309f91e9e76e87a7286e50ca3d3c00109da01f4437887112fa256c4b088cb296645441238735286a09fca0c918507fe1d4498d881f23061f7c3848c1d23020d743d38fe1289201bc27194d90a4d52cea808001288a457c03e824b00ea1d54169829706e21ef48c05433800213b476e807d011600b4014943322e241442a58631269216b4a2f541b848e0a025d2c2470e6a531a000c07d174a000448bc65d28b9000603e945d213e3b748ba80572a0201f439984e5174a18ec28c891d12b6232c48c897d122252cc8a8824704fe50dc00047078eee5352000c35300fa1ccc2728edd00ae146448b897b10da24644be891101160094000943303321c1c10f80ed283552ce76e917509ca51148af824b05a610943a982992923001c0368fe10e0e52d2a3dc4ad092d2e96a419501174a109c60e950101ca4cbaa1ed329296530f6123950d06ba51ea5d2d44522be45d4a808ba522a2427c76e9437213e30f4a808edd00ae01f4045802d005252448b84c3d848e3b7402b807d0e6621c44ad88cb283209fc1ff8c1d06a646041ae8fe101ca040260ec07d0e9650f25d2d09f22ea384c12582d3084a1d4c14c8295099e01b41b88fe12302172461e8c1d032a08cc5d254538e96528a14dc071049610ac14d4707a88a457c76e807d00221c1ca29945eaa0301f44199168928f092c4a3544b848e512aa75c0730a45532e02a94cb049645424a9c6931297252c4bc8952a9bf1964a2e54db9046460aa6cc54b22e1532e02a805322a2427c4a3c423128d52de03792f0a95f208c8c254a780d606f2a4ec4a109b9524682894650fca1c9ca5b548f8ea6529a43ac5d1015a24d44bf8874a91720ac8c254898fae01f2a42c83300f9520e8c29481904e01f2a1ed31b28c929be0f58a6ea86301cca7554158c461aa2330c4ed00e61984293541380ba50528bec2ef0ed114963a3808f89da149203ec08f22fa1d1c03e852b09da504c292c0690a49504e76e808f2862023c03e852b262a45f2047d413011e457aa09d4131dba01f4295917d089f0bbc3b6408f811e504c76e8063089d504ea09943d29b5504e047917500fa14c48b8852b28d6460c4179168811f504c04754778082027aa09d43d282521e64bd8878a87b45f403e852b05da1db2a09d17d281e504aa1cc057038e04ec3d65413a9b63b72997c1e928ed2bb600c81048f5b102c32094132919023e8ba916900fa14ac8be808f0f5a3b7417794af0e8a2bb2578c1ed14df00f405047ada2ea01f48be853122e222243d6947891ff18bc33e48898e3a520a3d6d1750f5a45448be807d0a6245c438e9169055a5214030852b20a2075447f86f70e8a46149d688c712fa2224a1c84eb008e02bc28580230c0e18bc09c932f02b923fe8ba917d00fa14c48b8871d0a561d92047c7ad15e23b74047916900fa14aca4781e70cba19fe33e867f0d66056e36886de811f1eb45788edd22a245a48af82a700c201f4295917d213e028c463897d1112056c462871b23061c748b881c9287a00dc047415b8f5a4544030916922be0a9c84f8af11dba1cfc03e852b02b646143209415118b53fc828444f9fc2045486e415b80fa14ac3d6915100c245a48af82a7213e028c462897b11fe100c5788edd29fe41440e4815b22e250ec8c183cd089d056e84f91690f5a2bc476e807d0a5645f48a8915f00c20a9c051874529fe41440e4813b0e7e505431d876b118e25f44448857048e13945378037012600ec0028f7f0cfa181c05f815a94df01f48be87450f5a4544030916922be0a9c84f80a3118e25f444488570e7e091c27290510392505401b813b0c76144400280a714de540ca884a6fa13e04ec8b481c90c0e05741e691830fca207c265842d049e12141dd84d914de008a578d15f00fa14ac8be80790a620bcc8b884eb0e3a1dac3a29185292252723d6d17d0e9245a403e852b0f5a0b5c576d42529151eb68af94811fc21eb4a57917d0e92092c215829905ba044476e47ada13e52048be8749049645a403e852b29963b7416e87ad0ed6) (ReplayFast.packedGroup 6 0x83a108c1f7042108260fb8208841707dc10544ff89c613fa116c1f9045908a60fc8228844f07e41134283848e0a0a13dc24704f51466272851884ff091c13f427d848e09f2485c4cd25451dbe1cf876e8a2b139428a451b89ca146a45bc90d116d22ae48688aa913f243444f4885921a221244ec95d1139217e485885e90e7242c439485b92b6216a48ec95b123902b64b780ac924f25bc497492592de249a46ac96f11a922064b788808e8325e43a0490592f22492477c97911dd234e4bc88d290ef25fc43b485392fe214a481c97f125504f64c0813c91ef260447b400592f600123f1c9730fc51d064b287408dcb258c372469392b21a4a443c9550d2521de4a886928903241424048539206120209ec887027902b643b80ac800b214c002485b90b6001242fc85f00094c4e37c879ca5ef1cfc03085c127454b9e0fe94e8a5871d34a0b52ad80b6543294dc1ef28c54a46030948c886b13b421a43fd89da0ff2935c24927e5095e3888256a30b13c49c9518380c24e927a9c0351ea546062779344a2ff1b349af517589d64d228b8c4c1258545a6124932aa2bf13ac98c515180e64c4a86ec1fd24d5427e35a92e6829308040a4430d849a0c3214bc24b052d0a5612582948afb13bc2be421583fa085210bc1fd042d08760fe821c84e709241394271849209c2136c24904d909be124826e8527092c149450789d6141a286c4eb0a19149e2768526877f093c1df460589e21812135c24904d508d60ff8234847707fc11d423383fe08ca284c4eb0a1114162758504850301c414046618ea21982383c24d0e0d414603694e29fc3132c9b14f7f89d64c72589c6c1255925a62d2850882b31244246842e80fb01f48ba815900c22c4c8a8495788d6128423648c58342008a074c2d5013d01f6074807d0a47019427685590cb6148a1a8c06704960b541b7829686970d2c243835080fb255c074807d00ce427c02f88c522e9255e074807d00ce0564462c7550ab24c2a03ed09f22a201f47bf489385d6026a1bfc69309020dfc4ab407d81d201740ac80690ab201f4a7888c480fb03a402e8159153a461420581f10ab201f4a39915f05565064464896911263f840ce81390276414401e946129b53f86074855900d213b431d85229eff427c8a8916900fa01740ac80e9153a522a76ec1790032036a60ec069163b1d349854a9d8ab213b432c843482b352148b48b1d02b2070c03e8a9d22be517407482eb0cba109c997846d0db230749ac4a9d80fa2a74a2e4e138ee61e6a54ed48522d22c7454e807c963b056484f8b1d29e52e96a3393a2963b52248af8159038652148b49481230a01f44168b1d0c66460a58ec0e905d601f441691830fca0fb49fb846f253605f439084d50d8a2102589c0e900fa52148b4891128b92b8639194a892fb0eb494783ae920f131c948437f92ba241a14cc2d900ce092c9c7874f06f20dfc14c4917878205fa488c06705b2142a0acc15900fa52148b49481230a2444a3248cd92162332488c0e903da00f431983ed0fca51840be929b27ee008400f84b30d8a1b9c374934a8caf0abc5d242998532066620b849682b345d4074807d02b214bc8b8943b28c90566a80819922a2414403e9175122e427ca32807d0eba03a4a1d9171006e195c0f8807d0e6653748c2891121ba05641ff863b032a4c6c55e874b01c92446a6e918501d207c403e943b22e21c2c2729419159a231c3e4897d22fe2444390948708a22b3a48bc65700fa2c4c07481f100fa245c5704b13884e5172570c0e90c1701943054a9d884e197460e87c12301195e07482eb2912457a307c0410aca50a20ccc0e92a020b64033917500fa07c40cc852b0a5e02840209170833303a4a8081f105b2019c28591850496414403e91750e66384c4119183287645c4307909f027619040cc943f07fe0a4c235846d09420f74260849721ba0ddca7b460f81d20b64033850b03e2092c211829305321d3c30786572681183e074860b837a002c04d4517816e03fa27ec74b0ee61c0a27dc03709ca231c466897d1216244448f84fb09fa146428b860f0c161b242ba894b8d26252c32349ab8136251e00480fe8503092c21592f681d301f476e8281053a0b148b480e900ae532c8ba40e99dba01f4140829d05624544074944522be092c03a875529420a5a074c07d1dba0a04158915104960b148b4829d288a457c4a38edd286e01f48ba873309ca3b7429b80e90c76146448c897d122226ac76e807d050245d439984e50a6e03a431d8519123625a444982b122a20a74a22915f28f218ec125836f05260ffca3f819e935701f476e8281056252448a84947a13e108c038829306de5422074c0e9288a457c03e8edd05020ac48a8829d00e2092c1629169084652841494857849610943a9829481d33b7403e828105624544570909f1dba50dc074452184960a6414b841706cd03a676e807d05020b148b480e920a207bc8ba84e50a6e0a7415891510a164614a17891b12d2224c320824b0eae384c4d58b130ae218c40258521052e0a4c37383ff0a1a067409c802302f61e8e36187a28a4345d403e8edd05020ac48a8944522be0dbc1b88fe12302172458e40e980fa3b7414082b122a22b8476e81c7027600a403e91750a6e1ccc27282810562454412582c522d20a74a22915f0a16)))) (q (q (ReplayFast.packedGroup 6 0xc2c381473b9236176403e94a9299652342b785c100b614ac48890e50e764e8c48c92e105b2019c86f856503e2436469a93f91ec12f9e110864117cd532e2ec948d0ade435c41990dea98f45644159164a92320cc8ac5487a8ce4ab2a32c6370a194fde378879aa0a702c4186491b80fa246c8299172a7270a9c05150a18e86528a829c91b27ed2c3e3a1948e9237246c2ec807d0ade1f547f1491b8bb215bc58785d900fa531ca54891b299601f458685d90aca14ac03e92f7123e233448c805b09ca045c9a290d9210a414c01d93f90cae004c86b895d105a438a829d2e1290e40dc01b936f0afe160ca48491ba996070c02d852b25ee246c48f9411119a07b40f8939321425194829916b0276100c0cb5393822e4e4aa54c5d900fa1564a5454c7961e01f403281e7298d532e08b90d2a98f4fe49a25491a1c20cfc0df548f8e321d9aa3fc4cb092d50de483846ca83b1adc41d4419883206f29fcc03b01354fce26084daa74b1d349785393a1ae195c8424b0f8bb215bc5875173a4d23efa587c07d161e4fcc7f1811922c12e9602c9392961f176414e852b00fa0bac58793f31fc6454c8b58ba50ab245da5d2c5c128f12c3e1758b0f1fc620cc7ed4b0f80fa2c3c3ea90a0961f17640488099053a14ac03e8b0f174a4fcc8bb915322e613942e0805b25ee091c9d2942f1232247c1ff88cd037a09fc09c813f20a600dc0758858a7e71f5403e538f89a2459e36c9278974b15942ec4b0f8ab21762586c11721bd2bbe35a85ae95870ffc0de45d9a7f217645778b0d15863ef405282d905aa3f6c7df81cd271d2b0e58685d9298e1764052807d27f217645778b0d174a019c94482d9161e2b0c8b34d3580665072561d0db04420734561949115fd2e9603392891a6a0284020803b174934d616a811921312c3657785d927f22c349f99437014a0bc47eb8fbd1fb6100c7df81cd15f24c9457f4b0f80fa170469a8b0ea8bb1c4c3ef54378bb22c3417780a49a6b34d40c7818d19ee51fc5ee4b0da7e62c347f18fd90fb201f2a19c18f0a312c369f98fe327f22bbc2ec807d014a3ef47eb8b0d1fbe0bac7ed829d0bc251e27dac63129d92c3603484351fd220ac7ed82eb112629bc0508f451f6a01047df8fdd038a081c2c28ab529162c329f9c5d9014a4fdca418aef27f201f4175829d291e52a42e0811721a651e486b4fe786aa09fa577c5d900fa4fcc5778fd700ce4a24a2e943700820b740504aef8bb202949fc93f31f7a01f42ec9433290251744448fb528763f9c7ef873f053a0bc47ed83f903920f34a09851115dd50cea1b8fe3286610d4a1d8fe910463f9aa63c2dd014952ce2418436a7e717649f980a4a8bf1c7428453f3a7e60bbc9fbd4c700f94e9639a873f22ed256e3a2876a8bb34fdc7df948327f2256ca2f803b00fa176403393a5013d17667df8fbd00fa3f5c934807d1fbe07b47da81f11fb617642278fe28bb3017c1578657106251e44638fe725c250ec7ee80370bb24dba9fbd48312b6517c9fc94b300fa52a42e0811727ee1db2a59c03b2966019c03e809f05aa531e08b811921a952ce03e81f1295201f42e094b3022e435c86f90d3296b100c157942ea967523c03e54af894a4982a54c11721b552462618232a8f3100ca17495b80fa256ca41945d022e436429690da92b7517c01d807d292251e4a1b8fdf0e3a53b433981ed03e250ec7da8fdb1fce0fe41e6895b265633724adcfbf0e3a256c934547980d245f4a3c54a185ba019c04f549183da520ca2f803b00fa07c4a1d83f927e61c74a768673022e436c81b90d721c617041e68cdca91f045c84253f380fa520c9f9948d822e01f297dd2fb22d645341559158a9171b0c10b509b80661ccca0e94670a313d7616a806725d92e967ae90a1213a426c39985c100b600cc5d2941ca9131b4c11a548780b2091c81b8f61210a00be09d802f01522162a42c63724fd520e034930ca90301a48be547f899208caa3ccfe303e250ec7ed88311fcd02ee2bd80ba9c2338443544bbd888611245de5465a142088486f546390b6232aa30c5852701517e9a2807ca8bb3f7c2968fdca7f301f498e803b268b4d147df810d1ec145be9fc91770a7245baa2bc0b30b3a4602a24d2e10fbd511639993a2a88701641aa873504fd50f63a68526a86f3f8c2998fdea8673f8c29c8fdca63b019498e542fa306508ea2b9290a7ef0a7417782dd27ed50762c2936ea7f314cc2969172a7ef3efc86d90d321aa016c39f835526334c648c153f3a1be14cc86d53a585aa49a29c9d2f70e7e0d5498c538f89be2bfa9b1c4c926bf1b4c93c535b8d7212ac10d53498d72085a9a2c11702463d12995c5c10b7e3f9298ec1e701394c6648f88cd04fd4bee97d9161054e454a97dc2af0582452a976c37125771d3c14b52a3847e2e02944c7550a4d49a608b812d1fb145f63a385268f4f4a7c3d34c3d8e96510a290c2d30a41260602a941c92ff07f49fc497b83fa4a224bcc49f24d125ce39b8c3c8f5b01843d6496f84964bea4b4c4eb12d1259603680e8912700ec449496380c6224a4aec1ef28c1256e3a1917c92b30174a6849558e3253324a8c06129b9028e03080a2925f0914976492ba6b6164a106c1f7041908960fc8224845707e4115490d8d864aea12ac24504a9096e122825a84b3091412c420f83ee) (q (ReplayFast.packedGroup 6 0xdbc07f496192c249721b9d15106e63ec2a85c7490ed554260a78f3d039e071c90983e92101540694185210dce09c413783d906560d9c24b841d05254a0e19b83e504d50dce14e814f1e7a39a4083902906e6496415882c505860af48df921323e64634036836f05260a5c20b841d0dce09c413783e517930cac24b4373853a053c79e8e69179247cc82891bf05460ab48c692130e3e09c4137833706560f6424b837309a64a0a5e4c29d029e3cf473482a9056a46fc8c6806d179145ce0a78f3d0a5614d42989172a2a3053c79e9151231a0a8c8df82b523e60af4a809258a9ef53dc8145505829e3cf4a81c1cb2285540682894fda052053c79e94f7821e450a8a8c29d029e3cf4a7e921322a246fc15882a929ed53f614e814f1e7a0afc16294f7a3e6496419c94b4a2a30a740a78f3d1cd253dc8f982c322a24964929871f0e9215a43b554f7a4d20ce413794030dce1ba41ec852106ce004414a830d083a125a934c3e524d11b8e03380a0829f1b8c909814f281e49620a7c14f0fae47caa79c56b014953562968ba48dc7053c8f986e30ade20bc92e871b0f8a53543b254f180c602bc7f254eb80620c649bb54e9806e0f2412c54e380ba100ca0d54e18e5209c2a6fc1a3276153563a1925aa96b1c7c1375429922a0db412c52f780c21cfca255269868209aa8b9d25324621c744b45151825a450a67bc03f0695324638b937725b21f7a5e4c7490e3e2be6a60829704e2241c13748bf8e5609c20a7c14f1f6222fca6f9028837f01042b0809e829f053c8df82d500ce00ec04f856b037d2176395826e837f22fc9344197867209ba0a7c197117e40a402c824715f2420442e85650ab215ac2b792312486494c92c84e3006e1c2c2e092f712324b8445d936f1a6a1f7c2bf8fb100762f2406f80a710b232440a781bf053a0b8412c918c992307c40f39213296a43425e4c30f06724634152892e90bb065c13a88bf205251cc909885d014a079c8a190d1086608842018bc90466133467b80f119212176a39921305de1b8e4199258832f22fc814805915f24204295917324a651cc909885d246200dca14918d0e2e0a841e482591172257c0cb80a505de496439a86570a5e09fc868924306ba45443a6925a832f50a48c6885d24621c5c295947324260a8457c9081006e0f2412c88b90dc622fc814805903ce450c86882210806065aa14caf921022174918803709c614aca399213117e40a402c8247007e0b8404f942900d243448a192430276100c110852f032e4964448871f10b209bc05483391f612176295917324a622fc814885d231a3dfc2d294e090bb2be4840852b22e6494ca3992132876497402080350e2a0a84a6a925905de1c7442e89691f6153867d894df8212450a8b9c8bf22e640a257ccaf9248601a42ac94fea57722ec21f825895f307b401e94df237e4aeca7f80a528e6019414e82ef05c2484c21990d124b24634051870d118e22ec57c85330a5e494c91894850c62497428383cb0b4a09640188fb095f3100c57c81cd2285537e03382d501354aee2b792590ad6494c45f902900b61ccc29585c12746247c46692bb00ca434432b92132536536e416925ca5771594918856f24b215ac92988bf2052016c399852b0b824e8c48c92e11a6a3ec448f88cd11761c2c0f6803d0136224c14e82e124264a448c6843f007209624d5c06929f922fe45f829d00c64aec90989ab03e2026a4d5c9ab237e536c45f803f231a0a942b7925893574aec90988bf053a018c1b781f113554aee45f829d00c639a4a6f918d007e4aec92c82af237e0d441b786e7052609bc13883b5066e0cac24b84c902014aee45f829d007e536c2b6871f24a609bc19c92baa9bf0aec150925920a246faa6dc063117e0a7404f803f231a0294a6f925920a246fc15094daa9bf0aeca6dc1f1242522fea6d88be92cb15fc2f548bf80c622fc91880410aca027a45fc965004a00fc01e803b231a42047d8871710ba15bc2b592590faa494a42ec0a528e6070c0f39213228643441e482070276217412c488b911622fa4b2c063013e14ac4b254dd8082159c04f496580c6259492c82ef299715bc04f4965a9ba138ca65870b1f6200cc0f681f103ce420490990d1027625948df824700ba195c46392e110b20306060938092cb532c4b292bb0ad6494aa6ec0630136536e177925905d653664199212a9ab50ec418925ca9a305a425594cd8d864982a65c063015e50543de925aa82b0dd407f532ba3e64bbe1ba93daa5773ec40919142922f00e43ef82590c0e245a934d02924a645ce08b914291f31cd4158827e8b7321bc43688bb12be09649bb827f2836126c1e282ff0972214c47c840e8b6716cc34c85b89587257c7f2929100322b0a7f4c73f00c20d5c2df93189fcb1cfc030895f29c209fa7dec3810e9e4bd248dc3812575180e30187ed02911cee3169414832f04ec0e481968bb3246c033873b0bb24bbc7ef45d98e76246c2ec807d1f7a0264033856f1fc63efc93492ed0f7e3f927dec73b1236019c2ec852b00fa45cc04d800b008200ec7ee8f45024a3f649768fe526563ef42b78fe29f7b1cdc69a890f26fe4e8c02f8fbd050206f4a658fe8a2e71cec48d807d05aa45caa65c42310563f6a829c45909ad0cd619a87778eee414aa54c3b507e552363a982969223) (ReplayFast.packedGroup 6 0x302566d25901820cf4a7e80e720521e940a78f3d1cce39ac128802b159a490c02b8537184601b48df82f7071a221c617808a910f1c34015886f10da22ec4af892f04b223e424d82ff110d30bea7e806b2a0a4342611d51d029e094406094fd205202bc97782f718370e0407f4acd84a20304a7e9029029e1d3403792f12a263ec405792ef05fa0bdc7de8381159a107408286d7046d2b367de8381036a04120aed02902ba53f2508c1030115221e39a805511f2221ca0d496191c60d8a443c3b309721a4e1b188e7090116ee02180de818340a4a7e80c102bb0dcc0ae855124a50576a7e806f2052053c79e811f02564cac7d840c182ba053c79e80c1231a00ac19e869311724ddc18790290b7653f2349d243205253f448d91bf0e7e053c79e8055067a257c13f83530202195e26886d9109905760ae814f1e7a03048c687170e1a48c492c855f22a1184609592528c1b17842f295648b7b1b44426415d867a05745078a112a36494c2f78c23125630d22ddc39b23e60dd41d4415da9fa40a40a78f3d0a560dcc921853702ba49621b9c06f16390576814874306e50306814814f1e7a03040ae852b163a490c29b92590e8654620aec0c1029e3cf481494fd123646fc02a833d02ba490c3a68b1d25e216ec840855724b2152c2a8865b0cde48c492990d1005a16f4487891512be21cca0c865701160ffc909950908d516f6a7e8d35289a3ec22ddc0c102ba490c814874d25e22c740a78f3d067a196c337866b21a2071c569415da0520574ab092588603184ca2e415d829e3cf481494fd123646fc02a833d02ba53641809081009255741f4925d04e21c243959231005a022c43792e10fbe07bc3f98aca860353640ae902929fa246c8df873f029e3cf402a833d0052022c437886d12be09fc1a9830107d6536a180c14f1e7a00a49708961018253f44a3827082bb0574a8b908082bb5574a6d40c1829e3cf4a7e806b21a2540ca7e806b00de490c0a78f3d2ade496429b8acd2052246c8df873f21a2015419e80c124a616ec1f490810052022c436895f04fe04ec94884b9029e3cf429b833d00aa0fa48408029011621b49bf91830b7a21bc99083eb24ba0f040ae860d060116ee060814f1e7a53f403792432ade496429b80072052246c8df8055067a09c4382872b0e5248c42b8925d005a3044045886f0fe65122180c14f1e7a14dc39f84e500aa091c19e94fd01ce40a43d28e671cd60f041f483eb21024974014808b10de21b4990885912be4dfc0ae827f23061f6430883010b760d8c475869290eb219444340c1a05253f448d91bf00de490c0a78f3d00aa0cf403590d12ade496429b8c1b11964a4443a80c1005a157491840c18baa053c79e85370e7e139402a8247067a399c735808b10de21b4970937f2306146431f81930aba216491885770e160304a994875a05253f448d91bf00de490c39f814f1e7a015419e806b21a255bc92c85371836232c13f92910baa139412380e70f4a399c6179571011621bc436937f0a3218fc0c98859228615dc180811b10e955c60a78f3d005a009c9188fb10e5625a260dc33d029e3cf4a15808b005a009c918953f1f612b3681494fd123646fc868814f1e7a0cf490984331836073c2018acd0cee307aab7c71f270640a248dc06d123555b61e08258aad71be440355698de6541a2d5c0470b561422ab3c04504dd55969c09467a8ce460aaa5c72b2a95558e29a853124a6502c918552f809254ba48bc717122d558638f9382aabf1fa41df49618e0a1cac394896124615576024872907e209c2aadc0470a0d3ed62a58fb4aab31c34a7555578e56013428655558cb64bc23bdc77b06190dce0a78f3d0a5614c41b98768aaa700b404555518df21ba4403554f86de0ea2aa6c2df07d609c2aa5c04d29d95526a81808aaa8f16542d095458ca61934354488b911609628a8d15124a5545e0a795171e79513602284ed049201bc05780230282053c79e8e69276a03fc2669143024e47cca2694c4aa87545c04555418e1654ca92dc63122e940a692d90290f7a4962a9fc72b0aba25a2a9ec2df2a46484a814c14f1e7a40a4a9dd1f32a73049c8a155378e2e4e049bb857f061e4f5aa9ac71d0abe25a2a42c04b290925a60238968aa671f7c9c086ad0bea54c62c88927110d512e39c944aaa5f0b9c38f952d87d209c2a93c3cb2a4d54ae0399314aa531c5c9c0550d8e8e5432a93c71504b1518638b9460aa2354447d855258abe1da2814d0292a3b544c7d8477f8af21dfaa7bc06b279d40a6a8e90292a29222e445815ca2e71ce413f502985da484ca91925b05ae46fc39c814f1e7a0154171918d05da484c19e917304fe538c1a9835d21a254948145173829e3cf401588cb2856022c295917329ee490a8b9c14f1e7a45cc2988047246153de0a78f3d0e8e0ff4a7b552580d64f6aa91c14f1e7a075c8a1552186a64c6260dc2752426434421984031835547e35b8840aa3b494ca8dc14f1e7a4546094914286e71c74918433d829e3cf4734829d06e6001c8a892592a263ec4022918d05460ad415c91bf23e6484c3a4852109aa0cf41d755198e3e1daaa8bc1d1228554562b4876caa27053c79e95118236450aa86c55307f953963a394e4a2a3001c004814f1e7a0ac416182bd237e47cc8c680451f62053c79e81072052))) (q (ReplayFast.packedGroup 6 0x1fcc1eb88f12af623743c08328a59b13049664d33817a032496e8d32a89b558c5ef9577289a515e2539456aafb129c19e557b894e2102abcc75d186955de35c84a524c213140f784daaaeb128422f84daaae701b414955718cc24a2421743d78936094c22483d6aadf05a410a556b8e4a09baab2c7212ad61e7aab1cbdf0482265aab0c14313371fac3024997962a266c4cb892b162d555625084da916b22d41b1554980e20a4aa83c25307a2541c19448e98e4a09b245ac8b511d1550e35a815aaa7b129426d48a991be22a4108553b898a136aa9cc3a309b954ce17f8391064d548e2598840a4634d0c918551d89660862a8dc7811081541e47788daaa0b15d42c8428f851e4f92829c4bf20a505ce0b98bdf979e27d64fb89f517be24ac5f0527b88ae135a534c3a509bd299612e83b707e505ce120927b15fe3444a6c8d13095e1ae4930814b24da34240b98d0d0d5a19b45328d0f127a17d4a83861894cb29a453289392a0a33a4a36c6b709621b442658841109a213c3c7946caa331d243b2551790ca1742a89c69f0b69544639194ec90d321a44a255098d6e20faa83c17324c234340b487f31981541633686731a1e3434a81c6cb032a204494b54fd89761b2c0ca8811045a103c47d88b0a9b71d3c14a54d9847e2db2a40c6b924c151ee0808ffea8db1d2c9a5545d85464652a24c8ab12894bbe36680f3045949ee97784a3289249eca2bc6b7107e0cf43368593098a1b44426874b263549eea24927b289b08fc5c1527b894649ec9e45449a546350426284a309ba4cae96886c5067e210297fc25d07e9420625183a12101399e3758e66a5df128c12093cb047e2ad458a927b83fa16e435c926109461314368832d109a136c3f6814107b652e41df527191ce23f2050c2e50141497697e85d0a4b31b4c94252438ea2505a918c7e7100d484e36681950a224bfc11651f382a208328dfc6f10ec946362488348a2a312341a450d18d1a1642851c4c50da22134a2c874b2a0d05d60ba9260a103130426e50298c421aa27d8c6b9295d3cf60ab8210814300fc0504eeb8e5209b2758c57d0d5139ae44188969ccf1be43cd4c2f897e11449384c1b809209aa312c2850709184638f826c8b731ae44ba45778d72086a240c07326190cf625f845909b50c5e44088b28623131c0cc838a85970b2c188806100be3ac2188c2cb1dd6017475c42cb80a6015402b90a284631c5ca75419383be4f8a0aec03f04dd053e15994ea8183156ca4040ada05253f4060815d0c220dcc92180ad0e7e46fc16b82db23e608c460d40ada4f649748c69259205253f4308837324860b2c0ae80c1067a039c0a78f3d1cce39ac2dc90d10c4a47cc08e8c1b05b646fcaa4824509ca21bc43688bb12be4dfc9bb92912746146418b83110812101c0c9848110b215dc0564c1ba9fa053c79e918d21a218948f9811d1f6202bc12880c120520bcc566c06d1835189681494fd0c220dcc921815d01820cf482882ed159a46fc909886d12be028a2dcd27b231a496481494fd0c220dcc92182cb02ba030419e80e70f4a399c735806b185e21bc43688bb12be4ddc12c8231093647cc82882ed25de46fc9098fb1252209fc1e1831308021a4a118d02929fa18441b99243185e21b44af915110de22ec97085b9210204fc035925d231a09440ae80c1067a053c79e8e69071a04747d880af0086041411886252462245c0f081a718460bca312c0430e3a515c3124c2f985e2b3692e925902ba03041768acd242516e68c69259205253f4308837324860b2c0ae80c1067a053c79e8e671cd64974995921305b646fc39f944924f616e4aa1527b8c2240a493d815ca89340a4a7e861106e6490c0ae925d24b20b2c3a1833d029e3cf40e3808b10da257c8a894418f661ba43b2532ba4ba463492c90290c220b2c0ae833d029e3cf41e481d5011621bc45d825924f71c149b8525da05253f43088373248605743a1814f2ac63cf28c6c15d018246341718c2ea4b305740a78f3d005a00a491888892101494e035927a8c4b1894a76461182ba158c308515185960cf4a7e902906a60e048df91438e7e09fa7dec80710020ed4a3d461182ba03043b1852b20521d0c19e94fd029e3cf4918802d0c2247cc1ba82ed05c6484c8c687170f661be4566886f25c222ec3ef952704b2181ca20925c959b0b2c19e814f1e7a548c04546378702308c08284cb28d918460a78f3d02ba15a430842cb82ba053c79e805300ae4344a18924282bb40a40a78f3d02ba013c029805500ae43448df92430e9e55520aec2cb02ba490a165c14f1e7a0b2c012802d0052009c91890811f6218dc0f78acd231a1cac31b863107d2450caab4637959a46343959259018253f4814814f1cd2484c418925d07e218dc13995570672450c17d806d1f79450e13980d902f93ef6057872b09d60924011814102c209cc1a08331092e0e0c07f4c2380da3ef2461c63311850b2e566918d24b203048a182cb237e0b34a6c42cba4b2053c79e8537159a4634611886d0596257c060833d0146484c16f812723e50b2e8a18acd231a434416591512426030416f925323e52bb60358aed0381494e0a781271e794546a7e806b029e3cf4060902908720bec977951085972b348c680c1059630be8f9814f2a723cf2611c33d029e3cf4045953b2a7a) (q (ReplayFast.packedGroup 6 0x124c2da8e3122be161c3178e3907f60f3c62a4dcfaa1a372e0838dac98eb388412b4b4f9396362c71a8581169e0c84705803f18e9371e08f8e30969f1a6c35384f30b6e272c6c58e350b1216042448495069a2d3c63acd6b023637b25a7c1fd169e00f46e182071bd9272e4e58d97021631d26cdc1ff18d931d69698db898db05cc6fe4ad9820e36e2517c551163928b6969810b1abd272e2448495069a16045168e5f145e272c0908d64945f272c0208a2f024237d2517c69b0d4e01042db803d007e0c742c48a2f15b204946e44ad98b121a6c35385b70912124c2b58b1d18da371c2978dcb0e864a041fd8dcf05e25452517c1fd169e081c56c856b163a31b45178c579bee14bc6fd4ad983fa2d3c10381251bf128be020803f007a2b643a18a2f28492b660fe8b4f09121a6c24986a507f618e462a815718e928be0fe8b4f007a00fc244849301260bc456c83f302a231524e5c6a709121a6c2498d5d008200fc01e85b713961f346ca874318ae366c517856f284a024c1788ad91b1a0fcc2258c549b371d0c2b6928098af36046c38d8f09121a6c24986a51b360fec31c8c569cbf0474ad74e4da5a636da710c8c1285628426adcdb31ab6388271ec7432815373e34d86a70b6e12244218c790b1238f47268dc5079a316a6ccc20303fe356e1c0810498af184c1e78c56945b12542478a2d25a60e2269ac63b07fe2ff602981c729e9292611f8d84945b16042448495069a34d43dd89cb0d4e1a6c6cc8e191ab629246bc80410b6e392c2c48bfd056e0a7c5164a499ab6366435381fd0d360ad459f8a491b9e012c2db8e4b0b122ff2524ca491b31356e3888d99053a095c46089131ab601046bc86a70d421a6c352820303fe0444082931e9ab7366401286a703fa1a6c2db8e4b0b122d3c27f811d1af200f40498dcf02a62b6269ac581091212541a686a7040207f434d8203264e01242db87bb1c9636646e78589063a2d3c524c2071bfd28b67148e5f14571d2414b45818b0228a635089e9891e213a4e5c9cb2b62365a4e5c319063a385a4dfc20303fe04122c0c489092a0d3435382010d36080c0ff85811c6a362c4df8e0b0642272c2da85b709d6008c12586f713ce386c4f4829d1a6a095c71788b90e7e01844af827f06a6041451680f31b5927a61258e1b0dee1bbc50282a52a4a38ca4e5ce0b064208041018a290b0e16247188e2d09d6008c12586ef1c3614242b0855f1ad60bdc1518a04937f362c71a8489092a0d34353820103fa1a6c1018249264e008c2db8e2d0b1228ac06289ca9377080410189e88b0316042448495069a26ec1008203137e0c6c18e8d870492008c18e92d31b121254244848f0d360e146bf8355108229224f4c26f04921bb401149bf891212541a689bb0b0226fc34d86a70b6e4b4c4f44a298402080c5148a2b004528be51785870b06363a517cd930b1239124f4c4950402123c10181ff070a56cc4f48023145a279c6ad8a2893d307fc5178a2b13d2356e0798db10b1235fa50eca1d056e0aac7044a1d9c2a0a7c71249bf8406080427580230dfa1bdc24792d32b461eca2c0c489092a0d344dd82010406365c71385810046092437786f71c2e0c6414f8a05143a392469a8e531ab626fc46388bb2ab21d9472e4d5b8492365c2448495069a1a9c34d8d5b145216d42af856105ed356e0fe80c7137134d6985854f0a9a0bda50ec489092a0d341248e171b2e0c640fe89b90d4e1a6c27985b7018e28a24dfc20303fe1cfc03089be8b03122424a834d1376389c6cb87a5040607fc27584ed1c92394c019873f00c2160470b83190e2e0a7c9bb8a1d11711606376826f0b02397417495b4943b257c4dfcfe728f9160614e8e2709da394c030873f09d639240198d5b092a07d40fe848f0a5e1c2cadb8913123a1f7c9c08d352746146435685810bea1b2443b89350ba2039c1aa8385137e032c50e55b780c21cfc10181ff1196510ca3ec27f28fa36e24ddc6a704021a6c101824b004613ac37685b70fa2365c4dd8e1704de0b3cadac11d1aed26ee0fe83191456031c4dd55b38402080c50e8a1b004556c618d8d86ab5f080c0ff811101fa35faad6c18d044d4d9e35e84ad26cd56ae1f5826cab53032c10755a7850a116c17d55a58ef21aa2ad1c24d04960e12ad0d2d100865132acfc28d05ed56761f8957eab3713ac27785aeab331fdc3fd87028daf0e640418136836b132436b81b5046d565e37986e7100d56562e6959390ca25320d4c6d7035208da194c4c9036608ca192c32908ea0c925efc49f018a083a3bad21f1e4e14c491943d78eea15f20b9c3d717be05cc1208afeab23193c354417387ae05cc688544d8d8a5132ac7c6c5096620faac6cee1230e0ac48aa55238d8a548aabfc72904e555be362957ea9b305ac9735231895655ba0b9c3d717be05cc91894d8ab170a142195231ab021ae40fe86d11a2612cc968944d2ac60864420883f02ce1c8491855898d721b7aac3c28502b20e1aac2c4cb103d560e267884eab031ae4946557f82d25132ab1c6b702b551362599260a54712cc96885a7269935063f98d3c9a771314aba4d33876653f266ac753052930ce26284d687af558c5ef8173289a4a8c252821918de34ec6a0839b1a661b14930814b02d20f5c231953a91e31e04abd43d799aa31bc61982530936) (ReplayFast.packedGroup 6 0x14f46364b1d95b239749938e592bfa394c58e8e630e6213b4af78e490e1608040fe8203169a036ca5e802307fa0c3c71382491b72385c02c835d00720a94ae055ffa4fa4ddaafecad91cba07fcafe8c6cabdf011caf755fda64e396429b852f1aee392401d95ef8b4a4ee2a90c495091207f410180dd01c201141a44ad9a64e39640ff93172a42394c6bb95ef264e3964a908d771b2e4b4c56c55fb8a624e8aafcc04301b557de0838d96abeb046c6fe55f385da5452af7d5351c9214c463655218d4e1a6ca90933b29ba579e2db85eaaa43125424481fd04060ba4177814d069200ec06d5327a64e36e408b8dfca97b0804101824b00ea008aa34c03b01b94c9e9938e1728d2365c2ea86a70d36080c0ff95ef1c6a579c187952100de52f407d8e490b5e0d4c1ba836f00721c5c9dc8e631c4e00ec39c8d7705460154ae0d5c126ed54869938e1725a6018c6bb806d1c4e0a8caf78e3503fe5484af8c37502015486729873f00c24b4c0318d770a6a07fc73185bf2a420402a5ed4691b2e011c2ea95ef1c6a579c10181ff00de03ec5a68375073e398ca5e87bf1cb957be99394691b2e175424a8489071a57b61a495e78d4e07f434d820301c2036c02385aea64f51a46cb85d50d4e080434d8203008a4c9ca348d972bce36e4af481191c6957a602281fd040657a2af3d4691b2e01140fe82032bce57ae71a95e98672036aaf3c063025635da993d3270b5e4ee2a34d469023e35da082c36f020951a608694691b71579603895e388460a4aaebc6770cda505aaeacb4d2615574e71382b11cb9041610181ff00da0412a34c06325a54afe08f81291b09371e6b98d65024635726c8ce311cb6512c7114d8f9b2637e40848db49b1336940868d8497f736dc2998db297372e6c5fd8107021a35ca5fdcd5d0226364a5cdcd5f1afe047c6da4b3f840207f4a344a2dab6635d24e5c7190ed126fe4df814d1396362c08d81091ad6018c6d649cb824e048408a8d5d00c635fa4dfc14d1bda3614085811d1b4a018c6b2414daba628b42b589cb029a04844e5814d021626d2118c0390e2e577411849b5a5a636920a6cd85139607fc0b9814d137e2e6a0a6c14d145a574c4db89b5092a123c5fd8389070e4c1c59f4bfb829a28b4ae989b7136a125424792d3163a0e1459fc2dd13c929260fe81ff277d27966c78d950a5e36424dbc723008215846e349b5abc6272c24a8489136e09241258347143a28144da831925a6092c6c4848f2b4635fc1aa8a08936b07f44da8249018a361a4dbca2d139626dc01f8a4913ca04846c349e5945a26dc2448495007e0d1c4f28a49167e00f44e58bfb063236025fdca4913ca122424a8a2d136e00fc1a395e52ba6272c0fe81ff17f6363ca79809502e614bc6c88b1d260e2e6e08a8d7e967f07f40ff8b9b047e2cfa5fdc3192ba929264f28489092a28b44db803f068e578cae989cb149236146fa83190ad62fec62b8b1d260e042c6d24a49807e37a24f2ca2d136e00fcaf289cb056e361c6f48121139526deaf295e3145a272c10081fd040607fc01186ed136e0b0415b82ab013627945249053938e08fc4f94a49969a122424792bf20a609c4a608a1c93cb2d346f48deb1be209c422a94c0936f1bb44db89e504e1281e62b8df493cb28b424795d7013526de0ff89e503fa26dc24a8489068e281c0628a48abcb578c6ca89cb25a6042c6db55e3aba628b4af0c56d0ed9577e2c2803306321c5c9bb852d2bbb4b649c055d98a6614e472149bb807e26ea4f1cde9056637c24c3c1fd03fe278c4c3823d1369574eaec89cb25a6574c08c8d7eaba7574caec55db8a5a391aae3c495091e571aaeccd93139604846fc55d7a57e2832503c201040628145038022abab081c59f55d3824a272aae8c7490ecd573e969931eab9b05cc6fa55cb840207f402483e92b9307bc0bc55258aba5492ae3c387137d5716013802d1b1d570e3a38764a37f1c648df879eab8349f413f559d80925672adfc00f0e0556f60b98dfaab77123c42655b9a5a60e12adbc1ff2a1556d63a1885aab3f14ac58e95b30a7a14dcacf55b39ae214bc6b755b1ab6214f429f8e44ab6335cc29c8d6eab5f20b46bd5307892a123c10181ff020a4c1c1fe559f945e390aaacc55d0b4654963178504945b28b496989cb022204746bf550b82e63592516c9cb145a3572a7ac2b72ab151f602b8518a89f0a9470554259c5a38c4a05c7231b8d4eb63b9884e9397362c6f692d31395397e10081ff0cb606e2710c70b0e1a38b40268e0a9b9f099c1a34dcb8e4615746e3c5a30a112d3e50280c513692d361008203289d272e0848dac90b71c642b487648b0307fc0b98dec829b16044e58b4f1c5a01340208e0b1ad6053414e82bd054638cc70d871d0ac6542a0a6c489092a0d342c089cb1c6a362c5a78e2d009a012c6e180411ad600946e78dc71c66382c12b88c1064209146b581fd0aba38846e58e2f09ca015c29b8c75169a053405f885a9b970ff46e54e219c6635ac350848f1c4214dc7178a2f0ea22142710ce0b064235ac10081ff18ea2fec0e181c72b3e06dc6ec4dcf809a382c71a8d8b04ae22e44af804b1b8601046b581ff1c42373ca058e2f0e921d1402b8e1b1c764a44a1c93ad07fe376471581e9284138862b18d8b1c6a382c1908dc3091212541a686a70d36))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c6b14b9f812a0a7456c833b008a553c578cd5d0212357a4f1cd69054a359a307c1ff02e6021c0ff81730c1e02546b695f30ebe35d2307c29d0912123c21c860f0676136c1d7481d858a0ab4712460f812a0a741a8876d05210d4615d82c51acd0a466ba82b91c29025614e8489091e124c0ff829113c6183c6e68b9f012a05cc6368067195a2bc41f983510ea602946de81e708622ef43af8db7044237821a8c29d0c1e31b4033809513c607fc0b98cad06a24cec3af881c9b07360c72b4cad8e92272a636c095173e0a743078dcd052231b43b68cac812b2e7c14e860f1b9a0a4404a8c6d0ade32b204ac9e31b2a02526dec20303fe0dbc07d4d95891e122414884da812b019c125820103fa080c0ff93bf16ae02540114d8d891e122426d4b9f8522080c0ff8b9f24ee36ba6c3c1df01352e7e4f182910c1e07f410181091b1a00ec19f80da8c1f278c148860f00c62e7c71581151b5d2e7e307806700c6001c4f18b9f137e045c08a8d77937638c25cfcdab054e36b250ec725068a09ba307c14d00760a74307820104062e7c011824b299628725cfc9e3091e0a4424484d716af07f40ff905292ab1d244aa49e3973e2d5c6f5874912aa2d5c6f5806705220a746f6814d0c1e278a5abc2911be20a7415382a116ad32b670a82a11c4931b663682bb055e3822636ce0d054a38725cfc291053a37c46fd82bb05822d5e6f48dcd1bd90a460f882909377169c9dc481d9b2a04246db4291853a1254247869b0d4a207414889bb00c6019c0348065070a375c6ec8da11bba0aac14f83551bc23754587952f09c237946bb8dbd1bce18e42e48ddb0c2632b24ddc291053a4fe40a6460f868a26ea148c81d053a08040ff8dcd0522375403281b9036e108c9fc8e091b0e2e7c70a94f300fa397c31d86a70d421a6c3528e110a660184307909b1c1d0a466f18291103a0a7424a81fd091e07fc031806700d201946d08dd71bba0a946f08b0f1bca0e2c1ae85c9176e2b8c11e8b568523378c14e881d03fa07fc5cf829118da19ac9e24d83abb63942148c29d27f208040ff81b91bc2360c1528dd705220a4c1b78dfc85230a441a88dfc8523080c0ff829101f637f60848da09bc70a746e6881d040207fc6e98065036e108c6f48b9f1c2d373601f8ad8973f15bc3b6481d903a1dcc514481d973e0a7440e86a700821a6c01d94f30b6237326c4c7190f3d20765cf8007007e0a74350869b014a20746c4908127fe0a5c713829d014a37a42b78e169b130294003803b149236142b592d31c6a37e240ecb9f0076001c40e908103fe080c07d829d014a1a6c35093ff0ad6362240ec6e7053a02945cf80070076053402083ad103a1e6c2b59378903b2e7c01e803f030a0a7424486a1091e1a6c249846f08da0fec3fe8291086e4ffc40e867a973f0a745cf809a9b9b122434d87a10f3e1c8441f4d8f8402080c37d86fd00452e7e6f18963173e019c6e6940f1bf936266c78e271b1138d60868da49c4f07f40ff93c49bfb389c6fe8e17022e36dc1528daa9c4f01f46d481171bd1385e6f582a51bf537f671182a51cad378e6e68185053a122424784931bc6019c50e87190ade256c21b84dd08d9378e14e809a943b2874719944f1c35373614e872515b209bc1a289be9b2f1d2c3d94d778ace1db2636c29d01492e7e14e94f295b30cecab5486190c24c9c72c8c6d1aee394c02b8ad91c922e7c70b803910c214ac9938e590ad2397415e8d97011612240fe869b03fe37f44208db98486090459e4d97973e385c43093271cb215a472e82bd15b2392438b80390a56122434d886f25c222ec3ef82590c0e0f043f98e65108220126bbc861264e154472c4b9f973e00fc6bb80452bea365a5cfc861264e39645cf85691cb92e7e9938e5910c22e7c636c56b1aed2e7e43093271cb22e7c2a88e52973f2b64724802d0eae21842958b9f053a574c16182c51c6a3904ae58dcd18da398c6cd8e650602243c9bf92ad020a36e26cdc7292a9931b656c8e4925da1d3c1b88071052a215c6f183ff015a04ec0e3943e973f1ccc56c8e490e1657d402b8ad91c9200b4430852b03fa080c0ff8d9718da36e406e92d30afe01b49c081011c4e243c1a98b9e98db365c0fe8203022257aa56cd3271cb21574430d3271cb22b6400388611c92366c6368e271cd236e4037806300d6394c6bb8de30a6e3974a9a871d111251ac6cb94ed1b9a399493580270c0e04ec0e38e170546222e38a83cf111549ae444871d2a6a1254244849324d62174138834d2be60fda935c4950912124c17182e7069a0fdc9354e6990c239249938e592bde54946cb4c6d9b3621847248ad9264e3964036807500ce36e47298d770a6e3974a9a95f6973f257c13f486183fe31b456c8007002e4c9c72c848f09262e7c6bb853d0a6239747298747297a01ccafe95f3250239042168e65104a1d9473486eb10c157f656c806f1b72044471a55e985ce5392ae0c71f05c61da25cfc4f315b2001c9938e590d4e1a6c031806700d201946dc8e530a5e39745cf95e71bfa57a408a8e34973f378c6fe82211c4e125424481fd091e124c10181ff1c2e54946cb940f01b6390421683490542100c1778b9e95b32b646cb92d31b7254960848dfc944b03145124b1d8e4e549256ccad91cba4c9c72c81ff2bde392458e803b1aee) (q (ReplayFast.packedGroup 6 0x22c6dd886d26fe2bc26b6c007029a010c6b64daf822236ba6ddcc0903aa50b44604da1822236ca6cec007029a07fc9da4d958e92001c0a6804710b635f25dec1f51b121d24003814d10c21c643b98bbc9b133624003814d10c207d438c8d5b000e571c0888daa9b132adc003814d10c207d438c80951b1236346ca8d5b8ee61d0c5decbbd1ab5366639f9318977b1dcc006800f09121a6c5de4d9584ea001cae381111b6636d47f48dba9b1b001c0a685691ab93626003814d008e14ac6ae8d7d9afa14c429d8e4e9afb390c29a8e449abb169c2f54d5b8f36035c3ce4ab7956e07d2604c71729d12ade00394928aa71d1c38c85530ec907d603c8861137e07d42958ae1156e302429b853d2b62390c6bf80072b3e4c1c2e24c0983ea26fc430852b15c22adc723853b1cae26ec0038c088c1f0924022802283eb07d43078e3298130444726460f824e37ea2e2c1111b6107d62e281f5137e2184307800700de26ec6be460f9aba07d43078861092a123cadc838a8c1f35742e281f5137e01e404a8495091e0e1c6ad8e1b1c6238dc6bf804505ee1544983860f181135fe4dd88609ab704443e08d5a9abb17140fa8d5d00ea4b4c6d6810f1bd935766bf8075022235726bfc0751b3228bc6bece311af704446da4d6d9b8604446ce4d5da5a6356c3e08dac9ab71a9c350869b0d4a573a6acc15504b12f9e08993b51b5917162e280070256171e08993048b8b17144df85c710c207f4101812b01b62f9c96c8d588b8f4ee44df45c583ea13b44df807910c20094016802b005252f42e2854b15c117167078dc50e4a223c1a2827307d20bea0fac9bf00f221840ff85c503ea171c012802d005600a46ad85d51ada16b46ae4d6d83fa080c07183451c1e370439186310a19356e03c809510c207f41018d6101c60d140008dcb1c1d171e03c809510c207f41018d5b025603744dd80db1ada0c3c1a289150b8e00026b6c57f173635826aec5712b99356e4308095000e010c6b68d5d0afe356c9708b9b025635826b6c0450086001c04a830f1ab622ec49781271bd1356e6ad820103fe21bc48c808b0222049c0e18df70e66146431d92d3037236740e38da09ab7080c0ff805700aa01446ad4d5d83fa03820fac1f51c5d35662bf85a70b5a38c49b78e2c97cf0254430830f068a24bc70541f580ae21840fe82031aba025443081fd040607d406e89bb01b615fc2d68e31061e0d14716936f1c1624542e3c36d125d07d63998d59017a02540fa81fd008e01147108e2d1c16171c070830f125e22e4460937f12264e8c28c93810aea1b242ed95408b8f011c7168e210e6621842bf85a7270238c4487937f0bc24e8a2e2c9bf10c22f9c7178e3700ae171c01285c48b8f38dc4dd87bf1c6117163998d59017a025443081f503fa011c0228e2d1c161efc71885a701c20c3c49788b911824dfc48993a30a32171c2e2954097cf218435386a10d361a94088812b0f824c7c72d8be7137535862d385ad1c893576012802d005638b470585ad195b0d140714be7800e4b4a5ded34b0d4256ea5cdc70b27012bc66d492ad1c3115262a4940a956f38cc29e8e2c943b1ce4a25827f0c1f0d746d6438b8ee61d343d9409590c20e2c14e860f012a287455b8e33057a382a55bc2c3056a385204ac60f012a0a744df8d6b1aea223c15b8d66943b26fc447c0451439207624786a1161e213a307c719053a1a8424794c3161e21421c5c10510c10d466ae81091ac90a4619f85a701c1041604a829d0d4e1a6c307838b05221c9456c833b008a01342d8888f103a04141a8481d903a35d46b482af1ad90d463078291053a2b64022809517350a461c58095053a2adc1488d6d06a22bc46ba4291853a02541c58ab705222bc46b04291853a02541c58ab705222bc638c95d0956f2bc46b38d69054235b21c5c60f012a0a745f38ab70e321d9c3a4838b067e371c95f8bbc87171c6458787670e921db42b1849503fa123c10181ff111e0ea49bc838b01b6001c9da4be7853a1a9c244869b0e4a2b6419d80452b5601342d8883f0f412ade4f18105156e35cc6b281171abd2ade5f38cad022e2ada656c07d057a395a5dec07d0546388a447c88f1b112cfe0258b3e93c72ef44f18d7497cf36dc15e8da8973f1d3c1b894a28c1f02543078d650c1e0a745f3872506762e7caf995ab1bf620b47004b9f853a54546f882c51bf5207640e8b9e97cf183c14e8ab72be615a46568af195e20ae41568e0895e338741518e0c956f37a415e8dfa8c1f2adc5f3860f000e01b44dd8c6c8c1f2f9c55b860f0ad20a746de8af11af60af40878db69af7043c6d44d619c7e0af47064291858a0a42636c10f023635fa578c55d15e12f9e55b860f0aba15a414e8bbd15e30cec1d78af11b192ef65de8e25054638525dec2b1057a38225cfce3f05623872578c33b075e1c941368ad9008a1a9c244869b2b56117c41f87a125d6389a55bc60f0aba15a404a829d040207f434d86a503fe35d46b78af11ad20abc1528d6d1ace1c9456c833b2b9656ac022800704da0ebc6b086391af63574228845f040e184c0db9373156d2bc63078569012a35d414e8b9f06a2359c6b68bbd000e01b44dd8af0977b15746b780390aa235c4295820103fe36f4976850b1abe35e46be92ad0b92246497095290afe17b433b866b0372) (ReplayFast.packedGroup 6 0xfd2202c4c51a22101435b8d12880b131468886d10dbe17542688bcf099e325c0b98d0b22fe22cc43288e7110222bc44186cd020203b42658ce9096e123c2418d6902663f0c09a87ab017a0eb42e88fd10ba60d941b1821b053a15cc343884708ea2db47ea820d080a50e47e28d6703d219440dd4d778bca04ca6b8c6c3043535be3cc934c9adb031c1074d6b8d9a213442484b70f4a49741154d69872e325a6b3cfbb02e63586268823281d3019c07445a9807e0b8456c459b808a0d1413944138b3616a43544411882611dc2084d5b8d9217d4656d5950c8932960a0955e91f3015447c4c6d8aaa4cea5fdc725068609ba5f3d2e11176245a5eec04b28c914962b38524977b00e438b87de976f019409f81df0379183e10082030c1d2d36390944695e331b46c281071b492a2629b853d1c8528761e7825893771c8caac466389da50322e3c74510b516063a288508a37118c179402f8e2e00e42c04001800200bc03485590cc657520fac09d013e07c417a4001805e00046b581f50aa2155c6b987d91ae907d60fa8001137e21845708d6b005e146c6ba95b1137635940038a2f260e04546af451b8e32570a0fac0012b6d00be000886103fe171c28d802f137e2b84ad9950a805f146c2e3886103fe198c0fa802f029a2b8450e81731bee37e454285c113692a161008203150a2a240114a1dabb2393c2978e44805f07d428d85c700c62bc40178e4f023236ca017c5c70a3607d403181ff005e36d42998a1c805f02542e3851b03ea2bc40338065009e198c43081fd040600bc4df811915c2036c06e8d611c8a0c3c2bf807d0e162f9a017c4e5012a218429785331c8a388c6ef8723270a2b8412394430c62364c463802f1b912bc62478067092a018c1c281ff1c5e38c46d685330b8232940768bdc83eb198c0fa4a1d82e6369228dc51b000221846ba866315e2146c72880011aea38cc2e3809510c2395c5a68063143a04645fd4b4d83fe05345708d832b79171e28d80950a562ef42b2856b0cc6171c7198e511cae287496981191b6d287603380631c4a2e946db4663800e00ec0a645c78b8e21840fe8203195a26fa2e3c9bf0a560254430849503fa1a8424786a50406036c06e830f0afe1e442e38a1d009e019c0318065176e0e146cb86630bb21c345f38e431c8a387c5d28db0943b07f410180dd0afe036c1878b4d0e162f9c9698a1c969b4b4c5a64c0b80c236625f3c0391ab5171e7058e2d0072171a5dec51b000235d400087d71ad5160618083cf2851154e39f806112be4ea413f451b8002146c2b785691ae61f6c6b5451b90c21c64a8c88610e324dc44df8581000e07f4101851b061e036a28dc8610b02001c04a80010e32146c027855313762b840318bb7812a2ef443081fd0406036c1a28bb6977b1a9c350869b0d4a38a47258e5b1caa535498f4bb7943a2d342e288b912be512c6c881191b552d3672281191b61287603e81191b51154e000809510c207f410189bf1af235a4570944b1ade154c46385a71176038c18783451ace171601c871726ed160604a800110c21c6428d814d15c2160401d8d8d0aa5160643087190b01146e24a848f070e35ac7178e1b0b8a146c0a6803b0b032d343b2451b9c5e018471b81ff00c601946d68a1d1bb217241ae88cb176e302c48e808d0a36063457145539ae235cc6bc8d6f1ad214b47f4400190c200042a9852b177a35f457089be8aa726fc2a9858110c204ac08889bb1b6a01bc96949519bbe072c6fc40018aa600040facd7f137d0006000858103ea04ac72741f583ea4b4c5f3858083eb16040378be6800307d4000802700522544ae288891b01254643081f50aa600044a8802b0b0235b4095807c9adb21842a98d6183fa080c656c34501b52546015802d03fa080c55b95c51c1e169c65640018aa621844df89bb000226fc2c0895117ce07fc4b9c06d2769254624a848f03fe0e1c0808be6800326fc2c0886103ea1c6404a877312a21e6c3ce85a7068a000443085a70e861dcc3d9835312e60e045f3c12b1af525ce43085a70afe015c04a812b1c4635848a192b32a51000603c812b0001254643089bf0aa607f410180dd0f32036a40ec017274d171639b873f1c51160643085c50b01171e04a886103fa080c06e80db0afe0c3c1a28e0b0e2e356a2e2cbbd1c6221842a9881d1c5e25cc0fa80950b8a1d144a88b4c8b8b26fc0fa85631c5a00b44308553103a38bc4b98495091e07fc2e38be70b8a36b40368d6d070e04026b6c015002e218438c809509121a6c3b9870326961f943cd879d1c7215fc18783450e26382c6add38125b24dda5f3c9bf177a38c40ff8be68b8f2ef471888610aa620747178973012a171c4a8ce3b022636b4036806b1c3625446ec4bbd90c2154c578c9bb137d16062a9881d1c5e25cc2c04ab78abe502a4b9c52b0a6214d4a12481d92e601bc6d685c58aa621840838d8b022635da2a9c1f510c2001c0a680470b8a38b440e85310a7638bc2a98e30903b171440e8e2f000e25ce0fa88610aa6171c718481d800e053402185c51b86011470580471c5a009443081f50e32025402b8dbb1c5620746ad8e1b1c6e571c4b98dac903b0b6c40e45c5800e05340228047004a07d404a8861092a123c55b8d890e922ef46ca8d9d07120a5c16d8da100ae36bc6b681d50b8a))) (q (ReplayFast.packedGroup 6 0x57be15d90d2ab5b099cad655eb80da01c47dd55db8f4a213aae7c5e11a4556ae03281bca817111458448cf9a62502c22f845d08a22cac6258083119e573c26095aaab9f34c4a05845f08ba114446795ceabb300ec1a355cf89521372ad5ccb929960e4c71a48cf98962cac0418d0708720e341d084d31972532c25c875d058e233c45688e111ee4a1cad5540b9a6212a4a0584bf09b5572e4839305040600044df80230f02035ca9054478952125ca23816d2761502eae595cf17ea502c69891712bb1359e1348d66abb3341c6258cb9299603b41c99429888650a2a05d5cf1a0e572c6258d310742110ca0555d5a9b6335442555d3927e225aae7d5cf1a61574603394c0ab9f130c25484daab9b0e9493955cb94d234c2ae3c03d07f15716146842eab8700e43065277899e49daadec083187d56ee266928eab73034c1a355b78316103aad9c5df026956c607786cd1b0156b601e83f2a6ab1b642689354ab572cac65c8bf51c22341aad4c3b7027e0fcaa65d4cb1a0d4a1e36c80e50cae08dc93c87a5101a06140739286ab3f03948b387a501ce0d8aacac81b10a155ae1f58348aabf04047248e62aab312b46b75501aa0216da93bc7b10f5e49daaa7c781064d4eb61fc83f70e4a122c9d6879eaa9b17846a9532ba6562ee2347c5e11c5203bc4514407915a03b4203868f0455550694f934aaa531ec43d7934aaa4b098c1f9551f899e1ec41c395138ea63882a85c5ed1a86442aa82c5ed2215540605e820e8537134436c94db05363882a7bc5e1026553ce246834ea9d34f046b494d582da0fcaa05ccb917ea532c076940aa997312c13b8cb8a97b07a411b54b58612125aa49c24f2511519634a9512920337b448348c5860e125a203c1f9115a23842038900834b0694462546180c6027aa28cb3b01da2d62a27c4d101ce459aa23c4a9092e0fcc13393b09147228c459544382023f0aa1fc2751ac2039c1b05439897a08aa982c201076e4a3a20ac35f08fa105207cc0f9260950b6133816d07f150a67fa9573231d509617a806705f950360778d229c2f03b425e8e16a8173f14ab990e8a80f237445353d981ce35829d4cb691ada33f29d3cb591ada32a29d1d279015e391a9c8c6d925094de640083f6a6e32384450417182c605c4011536f804206e29b5c9271c354da600e80fc92df15ec723429b853625bc0368d60a6ab25bc0369166a6571eac5f453278dce52ea98fc18f03b119560218654a633178409a53078922121c1fa530581ee008a97fc16100454bce11b92a103794afe63d80ef17611fbe1dc87eea55b28c45198702a52716dc2ae85b4a5130edc0115283987e03bc5d4527789524a3c95c83b90e0522d68bf84bd1169101e1af8407044949ae4938e1b1a45387640c8e1ca4d3058c0115213899e206440a8910a3e744bc03e82a521d946367e08fbf054a3f322ddd2610b76086a488d2b91222125a67fccff01de2f2a8a1c0452969426e36c8237084e2142829c04527dd3fa667f80f11925142e036850a9fcf01b4a604fb58436498402193d69cd3328461583931f8630ac6508cf32ae6399613b839321cd398e7df8fcd057a0a947408e311f81397e9b48f6521f604347e14e5da6d64f649524e5b823e3d9272cc4cf25e5395e1dc84969cab2e446b68d469ca71bac373881e9ca3303461f917f1751393e11b94f724f139360808e4c9c4b12a47124e4d9f8639267248caf01de2ee2725cc371ada2d1a724c0ed01e22fa2723c23724f201ac07f4e4580c64f3a5e4c4a907b22f22721c0470a19390600c81bc9c7f49f412c4e3b8fd61c0a71cc5a70bd938de0318d609c6b3b0c71890e69c67348c2f08d1b0bda031c87d833f1ed938c603382929c5f0c0c254800125260d1a716c0b5061938a607786cd0455389e32b8d9701c938961a48e2387b2125a710c6d909a2214270fc7b10e05387640a87029c37176ca824e19884e08da70bc6cb0455385607392789c2303b4707c18b0449382e3d7877e9c13132424b4197808a065a0bac4ab02e937f635185ae9bcf0d2c1a783030759379625592609bc7097417e4de18976484a306c5e70c1918de0368636859b0b34a804dab9b4236aa6d4c6c11b5131d60188c748f4700243d14a1d8e2a28726efc0572bf5377636595ac95132a24ad94ddb89624caa6ecc49d23e528460138a109baf12a497f4dd580625182648c039192110660a28418906f011ca2841fb80b23f9a09ec1fb02791f8e41b87e29b3b0e7c6ce4dcd893e3662636c06918d9372601c95289b8f01848a14dc58e5256aa6e1c4a72a750c0601b8300832701940c941758d7e05d26e0c04b1f6936f602292689b6b0b7c9414db38556510a6d8c4c326bd24360fe890c921707fc4854ca5894a08622cdc7250b350f8e1f18ca497bb1c9c5ee485d809a21726d7c4a72a3d36b603a928889fb13149ac84fd109936ae36c80e50cae4a143a5881e9b53168c2ca93911081368626181a89b3b133c3d882892591366635895a885170a2c03182f69b2b0a149f24d938da2501a6c8c6af17bd35b63588d6c9b1b0e040724d8b897611140c58225116622c447388fb250d36269aa82289b0705cc2688d789b0308ac18b81349aff1b2c0c682289afb0e6c4bc4625898e18926bdc1a7099210b26bcd27902e535a6248848504ba0d226b3c4a9231a) (q (ReplayFast.packedGroup 6 0x55bc03dc81d16ee233c27c878100f62c4c40e85f11a361ac406385152c264d9c9324515a4d6229a27cc8cf1b1201ee40e8b77119e01ec3cc87810ffa1fc42f8881d1a52499468d86af2c26031c2f288a7114a249c4a085910d22186203dc8cf04b6097425482971ade01ea13cc4cb076a1fecacc8e1d2b8901ee46787fd0fe220742f88b0916ee34a49328d1b19421abcb0980c7114e2294440892712824a6430c861d0d2217dc2fc84f709f213d46968a7914ea17941cb8591026e04cc3c1807b01da03ac0788bd910be06d448f86e519e614543ac87a9101e09e43a045f184b6097440e88cf08c229ec53b8b770be22c4c6eb83f91a360ee40a5816f0bca1ac406396131a52229c4938dcf0f021e543c7858f0e0613d468880990ec20be417e8753067e3ddc7b3882b1edd373e46785f11b1312a441e45f1903a2ddc53b8a7b04b6233c2f8878f2b32367440e88cf0f3232841cb8e328be317c4aac88ce948b20444aac5f50cdf1b2c6c445f184b617c41cf881d16ee346c06388cf0bca1ff469486af19420e5c337814b2c26229c440960d026519be40e825b08c2233c650839716ee346c06385e50ffa34a4357825d09520fcc24583b519e612e43378bd90db2393a337c0ed026621ec43e88ad1206385c1158d2d0d1a19bc2c684f51a2117c6230825d095253a214bc303073e0d2212dc81d119e0a5c12d8dcf148a1e6419d833f18562ddc68d875d0bca031c7b08f6d1ede17c42b689551cde0a8c7b14dcf895251341f68dcea4cb2c24a8d8b76948b291414b88cf0952499441e543789765822932c4a907ba133c947869b108139ae93281369c6b39ac0ee4a698d5e29a2522c81d075a096e12d8e35052e20745228781000250da522c25b060638d414b881d119e2914263846caad70e746154a61a89a0fb4ac7425b852e207471a846d14c2233c12d956b0f1e1e546f684a9107e132ca0492b92b5250842128e1d26fa285aab5c8cf103a38d414b87fd08da3f8433d53c1961255ac5bb425b919e12a441e881d14c20a5c71a90ff119e12a418783c107da0fac81d834921aa0d2c01a824d060e1c4412d88b926fe4f043fe800f00765664761872f0d0219ec295863b0a3a51f487c556b87da1ff481d951b82a634a271ac81d119e55bc6158b771c6a1e641ce8e329c6b207414b84551cd238d44674e6999425834734545daa364584a2e8efcaabf039c099551bac4a0ac415e914a9c6b0c0cab54dcf8d8a4b4419f8842852f0a5c40e88cf1856373c67984431c69399625d8d809c6b12a46b7950a9b9f30ac25489070d36546c04a4297903a0eb414b4a6982a60832480c2a521d10a5e40e82971c6a29a46e78e65120e24046f88d65057e30aa6e7c3031b9e4a1e0318067070929a671a8297103a29ec53b8a691ccb20746798c2b08860e7487a4e35899e0a5a534c3b52b960a3e0d5828e852f29a414b4e258cae039436c874b2a813846615844d161129a640e8a6121ea29a42648ca117b203b4a214a6994c230ac6508cf31c6a3992530cc2b0726328240ec81d08ba29a240ed081103929162548e2506921a6c1f58842903b2074606961b08a2307c25c845f15a610e446784a926ce35bc6218c370d5a29141c684d31bb62d1c0a980c70416228445688e111ee38449438ba8948b12a49e4481dac361144b1184d32baa233cb0d96232c2e134c228845f095220743c0832f012a125c95c83b907ba20fc34a84fd001e005c522481dac36117c228962309a6557c4679617095220f4abd87f707ba1a5434d88c5109a4ae43a58703103a003c522ca4514c226b404d9600aabf586cb1184d3119e585ca10845126b203943508bc92abd4f062548d6f2a4620f41f593c0ab5312a41ec95a8ac4b3b5c1528ee6ac47131496d88ceac43054c94c556b895255ac41e561f8952099cadc561d8952099caec561b9b86233ab0cc00f004205eab0bc4a90ff61e5441e56158916136ab09c0c7041558469368d1aac1322844569608ac1f0afc16182a9233d58360788d22ac171b54ac1531981de4c62b04ce291a45373e25493f91b9d581e2978f1c9b9f373c04d55ad876a10b271bc0651c6d56a61998496a9bf08dc0359278a88f026c9fc803d04293d1e7438f47023e3fea72ece871ce2043477d45c7a70616043b3432984ee110c8c742978b8e12a426b8ca114f630ac1c990f51bda38d41da84971cba10c43a9829700da0ca47e180ed17b1397687a8e35076a01c414b874921fa0aec16290d51d86099ca6f95ac9c6b09d414a8e350e920b1487e45c78952135c6508a7714f6511c12e82f305ea171c67983b5085e10b46eb83f30e8a56a403287e50e3600f40118703040623122e3c4a909ae32842e38b09088a0e5c87a4e45807602722e3c4a909ae3284a23825d05ea0bcc04680991a22171c5ec8e5d01da0e5c7e145c7994206a469680c11a46204407885df0a223f24891912d0b8e3912a23c4a909ae29ec61583931cca43d46f690e719e60ab41da842d1d860194ad681a3288d581603180fb0012258ab01c23724f21d2c03593ceac03020c13b8ec0a8431d9c9c1874510951106220818b21163b14a108065013557f630286a8abf757ec15c82ad21a557ee76082a11d7d57deafb82af055a3b32afbd0ef058a3b02afac3b7092d4f3ea5193ceab5b12a403295ad0135) (ReplayFast.packedGroup 6 0x117496884ad107e20f434a86c12a9a3dd44169583161e3dba1eec05108824fcc22e8ac70982364425687fd0fee1fec1ee95052bf2285424b836b26b21b5433d55f980f6014422092d1098212b4abd934d0d36553424b8f7106d63dce3db8f72aa0b110402884c1095a1372563c44127e6298403d8441095a0384360883f088201ec07086c11b224fcc22e950500a239a405e84c1095a1fec42084dd28420a445638ecd0faa3b2a6c8c44100f655bcafc962318d22f645bb8cf3018a589c2308f671b2220bc7ba562b90663dbab13c07b18d20314ae283af1ec957e603d80bd2c4650de5ec8cf32c02589a6c8c07b18d211043fe8d29286e36424b9d4b512e5387e3d78e1eabbb17b46a191c4ab7b07f425684cd29ab4ae4a744f4780f6580405e9626958f3d1cade81b3158e020c5d44c3da76a01bc03185709483001c0bd4973abf229021c4c38912e60e1a50bc011000e037a50ac7810d420254514884d142a285c61e539589821a5434d939526b1530600e800f01b5502ea6080db0406125a93ac26329a929d653a93b49a9b49d409944419a62110402884a109af4e3c26684d709b91aee35d85b70d4618e269bc5e10bce34da26bc37501c9117ea058cf2888334c42508051098258ac5fa807b1a0e110422f845d105657747328d528883341c02884c1094201ec64384d7071a0e8c6258441088658c4a688d4d0f421e2488756319a0e2fd403d85f92c5f06cc6a944419896341c5fa8b2b10561102708c3af1c2243d2b16c4a12c57114426d562991f21c340158e3eac4f06cc69156258de61d9a9f9c05109424fcab11c051098255d2b0dc1ff272a0392aded5bd163d585e18480cf0175583638c9420ac131c7c38d83f8ac030e6c63455c5ab8a31a2732c6cd01de178473255f78df21bc440f527590f625e44999274abbb321c1cc8c4aab8b0e6461555a381fa568a0d9c0ef0bc2228ca9241af836606bc0115525897638a2a60c4910612036c02195249cd30e741cd8c029c670e241c2825b8e9e5302028c0512c02298412d4777904643f212dd601095a01ec028825b0eee114422983a71bda11541da84cb092e38cc7b2954d0d8239a4421878d1c5a0c347e180090022041c04d8ec29cd301ec028825b0eee114422983a72c0211549e04e3380f6014412d877708a2114c1d39601095a0ed46f684cb092e38cc070477780f658043bb92d100a2096cafb83ab1eca553436084ad107e57dc03d83ab00a2096c73496010eee4b449e0477780f6014412d95f7075637b4b0084ad2b8a1b14a2683ed07b6210c3bb849709a23932ae2c0512bee39a403d960108da0a741d5825b01c2571476186c10afe12b41e0934d107e16b42d383eb21ee43ec86a802d0e2e14ecaee8258ab8b01ec02895f70756096cae256019a6257de25084c500f6014422e83a909b9576e7668ec1054a3afaae5c00701fd571601d93ef271e3932ab3c6d91c8d55660708f652a9b4bd45a880c718ed1dee05a877aaa370024723482b90562caaa82d3f90076004406d4f4795f6020c60f4e6980a201ec23083a71cd1096e12d845d01e9397672e8f47020e044c7c554e98d8a07f4a918e250ee603929dec6c1269a1e3471252f5818a4ef2300ce3701390d7e30086a8844b22b4470822506be061413a842ca4d322c4704c89903b11e8e0ba84ab03fa1b0ca68890d0f4649a46f24a41a75a559c1f9405180a212ac0fe92f50d8a548c52084d101ca4ae43b98e249483290403d80f5194231a45ec82ff1c114eb61f9872907ed4bd65208d309c1303b440e8d229b1313242174a79876a382207ac0f51941290e17f881c94830144255953a90f31eac63d482b8106312a3c1c2f505fa019c97a44f78eee125a0c8c317025d01460288b771b8629e209ec03d02f503d61c78c6880a303d40288a79095a20ac9b3883d107e1e0436087831b1103d60288ca08157178463d405180f601441cb8a79095a20ac9b3883d107e1e0434a86ab0d821e0c63b85e5018e13149ac93ad09b21dcca58814b07521e7cb098265114e0fd444083b5026604dc076807917624d5417c405180f6313c1cd80c5093e290c5208a79095a20ac1e09367107a20fc65987810d561b046c88ca91142229c2f2888111ba249c6be8591026e163c19383251c361a440558051005613dc23e825107f20fd40a5848b076a136464983a9053a096445c8879000a03d40c8813c8f07127c062838f05fe1e0ca14d407064d509640e8b8c836f01ac0db526b8e924bd2932c0630135393e02393ee9b9f1b2449989390ba21a44323482b90562ddc4158a791b9e3622719c7772699373e650839719421ff469486af2c1a573c4bc4d8980f631a253cc82b1a6129d600393ee919f160c6e4485f86c623843ac482b894254ea40ec7ab1169203e25e88ad11c208ac1b186c72bb51ea62ed89788f07127c6c88e548ec33924a7b8cae8eb321ecaa681328ea709dca144741857646522fccc87018a2e622fbcee91daa0aec77745f1abee3b1487482b12219096e12d838f0726300a12dcc0d0732313a03dc8cf00f6096cac74515819a0cfca12802284b701ec93688cf00f6145412d44f98db24a7a12dc8cf00f607f412d881d14f629dc27c83b5095209e426588c489f3207468d85e509f22c2467984452a0916063a185808a2b0fb4a2644f9919e)))) (q (q (ReplayFast.packedGroup 6 0x1e2445389271c3630fa203c4a703fe13041e9d2b9277903d6260953881571d6407a8c4f10be2ec40768397078a2d4405583ab28850f160288c5916a21274aa68c771ada179493340ab90f2129c1cb84bd01da014462c849d03ee28c451986c1269a20fc3c087930fe2589c45788b3110623b444088e710ca25b46c8836306c231fc23e847f0fea13f463d80ab26021b5434793190ba617443ee92e91906040c288868707a637644438a1081eb1d84650876116ee217c3b080f500a22f6466584bd01da127c17f8961078a1e94457822b0d8e1a0c4278bdf099622842038cf291bb132caca48d7897e49ea3b0c85f07365094062849f0eb2129c42f80510ec22f0c64580ed05fe1314407946311ae54ca3b0c8dd10be031424f8759094e32a423c95f9064e237c433876099532ee40628ca89aa7055c657c7f307a932a63478cae91bb217c72480c511ba12f49958be90bc2353246ece4905fe0f144b088af0f4a4cac9ac86c70455217e46e885f18d1258617f83c512c1237642f88dd16ed303670c846891bb217c46e80511995237642f8ca1018a217c1d580f511ba4e3c0738c0d097230ac679845b16123d940a88d52981b0bfc06280f5078a21f4ae78132878b031444183c50d122f7a46ec85f075603d43ac82ff018a127c0ff80e50f4a303425c8a7719e623746b682091a3605449de8b09090a069c6bd8d6104ea039c1b088e311b20c8c1e490f491bb303425c8cf314ee03943d282ff018a127c0ff88a1114e238446e83270f12346c9de848521ea112c58481a7287e35ea606c0e50f4a0bfc0628c0d17be1a241e288e3289e0d8a606c2ff09a22284470959e90bf217c5a8805118b212743ac84a703fe130c95c93bd18ee35b44538881189e5534591c3970bca513c0994b1982a2055c591485f8eb2129c0ff84c325724ef4aa680e50f4a0144a03849b10be10e458c8c0d16b24e9c654846308ae0e6c45388a50f1217945728c9312da23bc0a883b30fba20b41ea4b1980a21d6425381ff09864ae49de954d280e217c21c849b0cae203407287a50db20e3c17f8b19168e588c22b953316d2235c1d984b911c223dcab7840e96330144253954d280e130c26e82ff071e126c070954d09860ea417684631ede08dc58c882d02a23dd47a7865d1119501e5b18c8b28c6336424f8d99aa66501c6cc485f8986217c3ac4b1996321e24a148d98ac531af440356238f021e249a68b86abf31e043c4934d1951518e3c08789269a336242fc4a709b50f1624f81f7110623644298209078a0c8a3accd31190e0e6c42f8bf50bf2312ca3185f91732321c5fa87592bf232e2a31d62f1a0d385e03094631b8d1d661cd849f05fe03b425e8759115a23842038e1704560d8c6838d570d8e1e9425f9594a8a3588c312542596762d64a2882ff2849589e8bf8c7aac4712446ca55f988ae526242fc85f1a61382670488a49dbb010c76e55c587763652aafc37507554fbe1bd877a90bf312cae28d07173217e442f4d53a7de40ea42fcc8700a2339c24e885f08c62cac0a8843f0412229444c88a711020e6c0ec81851aa635842f0955eab8b115c5cc85f9293232e42619391190e0e6c0288ce7093a2cac0a8844b0412229c452888111ba2264a9987cf02661b64adec0e7047606140ec485f90be526465c485f990e0e6c17f84b901ca4e3c3d280e710bd55be0c293d906c54fbe02193eeaa0b130c36c80e50cae52d69318d96a9330e8c26f4e51915a39421b2c72506c9502e6a980ef0bc204cc43d887d115a2364714847906454fce469887ea7830af48e34365807e09c21b0c36508f20d823b3c71b0ece1bcc401536f8e3e0d2a93ace4902023fd2708c44916c5364624e86af02ae0832563c03d02f125ce0d083be917f013445f443b99e610ec6654441a5aa0f521eec00b0026026a13cc04529c1058e65c80ed17e901ee00d800d01b90146220827914c201ec22084ad04f201441ee84c7076a07f424b830929324ae44b98d95050a52d4217944d02c6568436284ad2b1e567453d934b00461d1403282f892e701ec220827900a20f74ab789732b8a3842480c901221925ce26387fc84f30f74220807b04f2114422a84532c020ebc4b986c1095a4f0441f497387ba09e4229807b08a20ebcb00955884f301441ee93f3296a01ec22084ad076a131c4b98279158e361213cc441095a3644360883f269a1e34a05805107ba4fcc1da8d9524ea131c95c849706d209e49c78fe1002e4dbaa05c07b00a20f749f994b52c02131c1da8441095a25cca0554b5874630ba9f9d27500f639a49f98e109b231104256805107ba131c03d83b512e6364293ac07b00a2110425683dd076a131c4b99505259a365493a81ab034629ec53b8ac700463614a5a550580f6014422084ad07ba0ed42638973067a01ec73483af28172b1c7b24973aa0a036ca05820312e55416022804307e51ff62568a6109b50f7602884410ffa56f41ee47fd80a20f742668441095a07fc95c87fd277a364603d954d1e8d1ff602883dd099a110425681ff257201ec9de80e087bb01ec22087fd25a20f0402883531b220f7422f9601158e3d9c7b2846d05be0b4c17682eb053a3d847b18f6f2c5239ba7a3c5ed1a863db2563cc69018a2dda50ac1131d851ff61ee8cf31e8e2f621eecac727e60f7403d80510882) (q (ReplayFast.packedGroup 6 0x1b5c26286952af620fc39094210ef62d8c70882530eba45aa3bdc2110d2a55ec253883f0e42131435092b901560e7402885f90ef6295c5e18cdd1c3a1784077878d12f21ac466c477b898a02ac14e82110d2a55ec253883f0e42508402886d704a61d74224916a8bf3131410884a703fe195c07286d91b864e3c26e82370bf24fbc9a8849715ca1a260a283228bf34ea43bd4211842234c21b1c46104c6024c17943238fda0efa108c957098a55d467384c512ae4f1caba8b99190e17e41cd823f17ea195c07286d9271e20343d29285046e039c683818503ee32e420384df08c6312c6d582530dd61d74a10826d22c107de1d9849d03ee0bfc25c83630d26238c47286891106236447d821106460f2420753c780a2339c055839d053a01445cc8c870bf2127412993bd1eca500c86a53bd990e4d44a058bf4a6a3101c1d449579a62255c9e2805119ce4f140558c870bf20c945954957a6a2131436c82370cae02ac14e93bd09ae101c4ab84dea77b02ac14e84c50db208dc32b83a909be13744abc42712ad4ea620d8427092e0dec6b0477b8836109c24b877b1ac14e9e148807c9e7b127479e536b9c364f845844f3d8d5e3cf25f1c7812c461e249a6823f17c54c665a8823f17614ba67f288b882cf1b0c0b392e89797068cae24b7796ee08fc5ec4b6996d208fc5e54bb9978608fc5b14b47968e08fc5d44b59977208fc5ac4af3978609045794ad395a609045d45301965609045fa4afb95a6090c5a34ae588ba555246fcb5904862b9246dcb6904862bea192c253073a020c223832491a70a94793486781da360236bceeb11d220f2192d301064a236c46f88d310ce0b243ea86d6a6031f243e782c927e61b5a974c0d5042d4b5619f83aaa583285c722496f8d3e25ba7f4c8b111f63fa282ec4a527a13fa61d9843d2b6d39462b594fe9c4b376c1d54d6f88c6137a1eac8ed07a93536004801902fd33f6a2695a102fd066e25f845709b502ae0cd80ab18552ae62f68d4321f51dbe3f48e1e81572ae4055819b0ede33f26a3cce717ea355c6998d069a37006c00a95a299fb01446658b771a622f64691885f093a12c43668d6f1a3635b445088ad126654945848cf30f4a35da3b7cab90156066c028876e91af07fc1cf84cf0606235a61fd2b909622ab23b7c65703fe0e7c267830314f629dc69884b1092e1dbc5c88c3e99c30a1422d8d7a99430e5c6504b19896234c255ccb19015612c455c4cb38af2365a657c7bd21f930de1a387730e4a1e6a220c49d0882364258ccb19186e39240808c939a8617b47e54c8b8036005407d4c4382023eca58cc19b16ee066c0288b19199530de0558d6f15712e463c787951c392e1e26881ff257238944204b238032004c07f4b1983362ae40558ca1093a35bc68d80c71ada229c4408b229573066c69848d78ede125a0cdc0ab2102066a3b7cca90606547c07286570f5e1fb438183bf0ede098400c800b01ba0d1a0cdc4c50156128c02892c11ade066c46b8b47182a30dc24e86b1018e083c72888a091af128c9e3419ba58202ac0288fe90d561af40cd8c43168e30546c88157093a2294477894111ae307c1d9843f195d235e7f08c470eb31fcc94c419b9fd21af42518d6f00a20e943ac817d03362e445b18b59157205545c383970bca17b482e419b894613141d284d908721d647f486bd0d5635bc028819b1916353466c8af319c2054c10588a7114a220444c81d9030a35840738c0c8337128c26283a509b210e446b87591fd21af46b7849d03362c6445288ef19fa324c65983b3195d33f67f486bd09460e943ac8b191ade066c26284d90872235c6a38cfc9fd3128c26281ff257255ec712c78f1c49351e1d984b9093a195c40688a1114e229447b888111de103c1ea81850fe21fcc6b0883f01ce1af46a380c7181933f624e93a919fa229c06385e5072e22047f48132a583312c9e680aa9e8f1fcc6aa4e698eb6471a72ad2d51bb1392e95c8497069232a43f682610e053866665843f19e5385e0778cdc9bbb0ef42174d77873e0a1426392c89a9b2d8c0638cd899531bfc01083be98ef006400580dc989f006406e4c3f852e20f442082610fd258a2606c3971aed067e2588d6e833712746c88e548007067c001819a9807092412582f4961315d42ed85d08883055c2204a1184be035c1a54961874a128c46b475989864b0223fc4c301eb128c26e40ab8eb202ac07a8c0308fe31a2443c4e51c2d13f63c48479a6d6229a07ac47901ea30aa23cc0f516ee11e406280f5286e03d4b0080e50f4a031469185e1271e039c6a641b380a22f0c0d98cdc88f311e407080c51e8d11e63ac80ab01ea13f4443960108f1221e36080511996131c0289601110e116c36c8c0d0cad221e0ff828521ea21e46bd86d901ca195c1278485253e54a227ec4fd071a03d423ccfe117b2031424f8d2d1a46217c36585e10d1e35f409984790d0e21ec43e893311b217443db832690f3112c584485fa81a2f623b0c0ef1bb913f6055840781ca0dd49c740f581561d64253840701ea2d1a203c40701561d6425380f51752031424f8e6909fa11e461f80ef0bc235f409986ab10fa55ec46c954e89fb02ac3ac84a7080e03d47348ba9018a1a3c61f447d8d62386a203c7590156101c23e847f8982129ca9c447d818a127c61b8e4b0d62) (ReplayFast.packedGroup 6 0x30acab586d9250a195c072874b0352207c37594210fca4e3c11b81a124c62394a16823b1a610d8e20880ab02c629dc53d8b77269e134436c823703424a14072938f1846195c0c1926311ca0d8c6cb8b1911ad20ae9ba8e7902423bea208c0ab02c62ddc9a784d10db2195c072840729690b1e1638123025239ca163cf9102363c220b1c0ab0306131425184db2102137421c838d074a058c5ac93c5168e1d7419e957516d22ee41d984b904ee104416388fd081a2034408884d0daa2fc411f8b94858f235447382c7021e0d82208c0ab02c6060c8408b5926561eac11f8b8c82c702ac0c184a3098a136c84084dd071a10e432b80e50db24e3c11b880d0f4a039c0c2842702c61044aba882a8823236c46f827706c249c4208482b8306195c25184c509b61b6411b842701ca07fc84086891055058e25184c509b61b6426e83a515f627fc62540ab830602ac14e816311c655ac698819f157120f67b28ec3020e3f0a11dc4d103fe30fc258829d0cae039411d89db0876463c8e3829d054a0ac48ac8ef5007e20f24edc19f0962039432b829d034e35ec6b0849114620d2458789da946312c441e800f008a2e441a6483da9c209c4392883c93b751741a385f980764eea11dc74b09a21b642fc891b085608ea4d6c0092b95255e0f2823691c7058c9e58182905723146cb44178012001c07e43d3807e026a0b1c0ab053a01440c183d302c60eb42338303099e34c4258819f0bda350c6fc8c3f092e106c20b83bd109650243d887af107e21044ab8b0f11c5058e0288183098a128c0b1833b135a060c0b1832b0742128c26280ab053a20acaea89db0cae392408094cb1f81276e14e84c52baa01444ed84970fda0efc00582710dce1ba440f8d9729ad276ea658dea9057060c0b1832b07a60e8425184c501560a74028845913b6125c20d865710963924080882b1d0200fc993827093b7060c1e983a1015607fc4158d652c0a39246d2416383060e8426280ab053a058c0cf81b313b6575447149ff898a21349ac874b094607fc11b8da11b564cdc3f6936d1079276e055829d02c606cc0c1819f098a276c42594092af62e7c47149db87a602ac14e81630366060c0cf83a110ae238a0b1c18307421314055829d13b628cc0b1884b1c92040452a8e6282c702ac14e8a3303060e8426295d513b627fc0b194210e8a1bac374881f0daa28c2550c019002603ea52bd29f1c761aa2519c18301560f4c4ed83a10946131414e84591466213442586a11c9204044158e810532463452ad4210e8652ea519c18301560f4c4ed83a1098a0a7442b89ff02c6508438e8a330e321a5434f86a1297239242db8c92946702ac0c183a107a6276c14e885713fe058c26294210dd228c66cb935882c7058c8c649ff83060e844ed810090570a7441549db8742128c262865701ca1b64b0149adaaf620f434a86bd0e524f4c42643d3815601440c183d31a62332c0cf84492a15255e6cd87292b7d23ee00d80fc91c717b46a191f287a7060c108c4a32a75060e10881832c020f4c9a78b7718d24e3c0ff865701ca1b6426893ef0e964a140d486d711c630ac40f86eb0fda125c256846704da332c21d825322b1238e0c183d316ee1b5c9c780e5269e1b649428c2309a206a432b874b27de07fcb008211103e1bac3f68497095a3864a5e88e291cb03e46cb48e38ef645a404980451f091dee17a82f301321d9236bc407075517e62688fe722cd0f4e0c180ab053a0ebc0289601042255643608ccb078a435477588e910750f161298c68852307fc1e941838422129c26285f903064f1498c8dc309ba55d419e846317c610e41d48bb903662da436b8b4704a61d741d9918705222cec5c680ef1fc653f4af8960b17290a4611f80c517d23e042f093a68307131410884a7030613720d9c4c5094e508438d87191079060e1e280ab073a01442fc877b0872060c5a88c591762317463d92bf0766549473288af010e220c6378d9118fe53f43338c82830702ac14e83a9078a014410884a70dae0e742fc84c50366094c6f492b90522212c426836b0f621ebc34a84972af620fc65487e903050a4610884a700a202ac14e86d70bf20e741e281b304a60a447b092f5269a1e4ca61875d21bd0a4610884a7098a1dec02880ab053a1b5c6f492b9078a530407086c1269a1e3441f8291269611ac03e95970cea34da3bdcdc3042106ce0288b63197a03140d943c5898a084425384dd01560a74028821107520f1422c88e30ef628ca471c4c5094e238c99f884d28120dac3d887af0d4255ec41f92b9092e1c843f4935d100d238e253841b272a55ec41f87810e420254909477b815601444ed8a57135a031419243c581560a741d480510422129c36b85f9098a0f1499f884d28121ec41b887af06ea1a84abd883f085e4ae439087e9255a387c4ff89db2982295c55080c504a603bc7a243c581560e742fc8211094e20643bd8a3314624afc1e286c1269a1e349a5477b903202ac14e83a9073a01442fc84c50422129c3bd884f0f5e0dd44718b6314ae29545e188e519b9238e262877b109e1ebc40c80510422129c055829d0dae17e412988e316762e3470880ef1fb5238e055825300a20a7436b80c50892238a472d34b0bc203bc355897891c738347bd92b901c21b04aa0477b80a2084425380ab053a))) (q (ReplayFast.packedGroup 6 0x5640a0956b04320a32164c159028255ac698819f2bb90a369368ab8843302ac0d58ddb042906ce2248cca835702ac0a081ab096634c20d5c15902820ebcab580ab064a30ac0d5843b199631a4129846722b106ae0b18141036602ac9e1821914f607f495c82152b1e548ca2692d12b42565c390815f100e1be440a87e90f3e4cfc24b80cf29460de401181ab086d08560a08d30836705640a083af2ad602ac615832521aa0f14665414182c602ac262814100a21ff4aba93008283131405584a509ba0a3426280ab094a05640b181fd062205041d08ddb24da3924aea8d430bda532c7f741418156058c252828d11c60e3421c8159075206cc0a086950daa49841bd814b19fe237c94192bf021e1d741d9825309360b241e888ed11a1050626284a503fa4d64426836b092e0c8c00c800b0282498410a86c301bd0dee055816302b2131414688e303fa12942358ca5075210e46a3958f289a565c1f1931b092e0dac42541b38156058c0ac84c5051a238c252832508d632941bd88df25064afc3ae825321be50840d9871b12ae438a1bdc0ab02c60564262828d11c607f4252831108d632941d492b906f61b549ac884d0f5e1ec40c1880512ae3f4a1bdc8e30156056425281fd02c61314146831108720dec3ae8fcd0366351a1bdcba9188e30546998c1e864b500c60d821486230404af8836927124f54425428d8156129426284dd02c60564471843908b20a3426280ab094a07f41c683a106f60c943c088e92c1a0c441b584970762106ca04821b24c202f40a5838911be4afc941849b2a0d0e261c4845f9f9a209c7ea431191d2116425281fd26b20c4434a8309043616ec2d3845f11be4afc94182530eba2c3403e445f91ca0e265698af315b61d741298fe2864b02ac0fe8163094a1314471828d06f60e840ac84592a46117c1c4836b092e106ca04821b017a312c5958ce7064a321a1c4c0ab2a460e34252815902c64d6434a821b017a0e2446f92bf2506126c12993bc88bf116498043899fa21edc7e7437babe20da49f4933e851b238c22c84c50156129426e816302b202ac1d48ddb260221e20c1c1fd11a905660b180ab03fa05641c68a31194258042678d1b095e0c0c24b818300a24c1412e92a52c3e35a49e18a7b0712118493b87190a29060e0ac8a311942133c055960102c62f640c1828d109a212c36386d50f4a33cc691885f1a5a12ec0ca822d116621945849610851b328426781fd2c0212bc1818497195236741c68d1b0fda0c8c9c48e590f5e387c72587951a61060e0ac838d02c602ac0fe84cb03063284b008d1b095e0c0c6bb8497077a34c4ac795230e42189a0c1c4a524f505660b180ab030628c40ac845f051a05a60b4944d1a610a3605581fd02c6060c0ac828d0966563ca91872109ee0dec518845f03860a7452a8353099e346c425876f092e0c0c1bc885f11ae40047f5852b01321cf4743805504fe232ca15808b004a00acabf8fd894ab392446b80991d0e1dee7248e4d25a204a471c8ffa86f704042678d1b06f6212a27bc0ab051a563ca918721096628c40ac81630306295422f428d946234c20acca3102c602ac69884b30d8a056427b805082b302ac5188d312b1e548c39084cb03fa12cc95c86c51fc2060c0b18a7708b60a34142877b267e562c0ac8ddd1c3e06ac9b486248ef7116c3908819102a1dec403859b02d60872146c0ab02c6060c5188fe11a62563ca918a7708b6040472488d701322a8499f87732946527c14682fa95431c8440a8675100d29de698888d289929563f28a338432201a22fd3c308be0144953437b86f6125c3b7cca90edd28c60c180ab094a4f2246ac6c52a811f0e25d8fe88b3f1c64967418382c602ac46a84b30d8a060c02889ff09ef4a2c9e1418381562354ac795230e4212cc0fe84f70306167c26792b910960dac24b87e90c4f29ec70f459f9c4a02aa0c1c4f701562354ac795230e4212cc3f288071bb60eac0c18219099e12cc0fe84691032106c53d8910830702ac46a84b309ee563ca9187210fca201c10c80ab2b1e548c39087e5100e1b140b181fd2786060ca85944d25a2167c31385a70d52442c42287c3222113de05588d52b1e548c25984c509b60e8c1d284b303fa115ca2692d107c613da4ffc4c515c9276e3d8881e91ab23541d18d3091bf385c5e148d591aa237c2318d3092af3d1c67348df8156237c69848fd805a36ea46ac8d51a611afe35f821a91ab23540b180ab094a238c176845d260239240558fcd105a3f4ca2d880491cb3f343de8fd091c702ac46fc4a52a750efe22b845d077d236e03581b891af17bc69b8ffa91ab058c080423b8476125a0dbcaa1036d21e60808e4924da324a36bc43b1855058e055816320ba1044698468984be56e2208c4d103fa12cca6a416382c6134405581fd082212bc95c94e91a6110460b186d686c7109c234423b88521a220c1c8791995058e32b80e50e96134436c80ab03fa12949ee938f29be101c0b1845d26a22f249e741638cae12949ee84d10db208dc213938f01ca07f4344849727de0e9419694d3042902ae0c180ab02c64d3c5bb865701ca1b64268938f046e1d2c94281a91846068453d8a7708220d8c615956b24c6207c47286eb284208ec4ab846704ce517211dc0ab02c62ddc268836303064d3c53d8a770822) (q (ReplayFast.packedGroup 6 0x13e28a1c9330f4a1742619c487186541760a881d8a053131424b4867897a219a800d2852002195a3acc6af0eb12d1e6c894490c312cde5a38b371e1522d607988b4843b12cc10e4f8589423e12800c6f50dfe207c26881a8968f2d1c29b853d23e93fae35e86389fd3445c32091209fb7458c8ab82a91dc93e463b28b2e9f0b0ed422883f693e70ed422884bf085926564ca89f29f032c2449988a08b6357ec62c45af8df61bb427784eb0b5e16c419f879c932b265411e89c69ef717946be4e438d6e13bc2788e429e9b1e247b84f478d6e304a7a2c017001e4ee40a64f439e86046c0938f8e9e873bfc0908e7c9dd704240878e7c9abf3a4408d8f4c86a34b4c57883511abd398e1d092d69cb707f472d4e5f9ee21f247b74e4383fe390a72dc6b9182539668ed915d06423e22726c4c1270d339e3888ce69c970c6c2e24e498636348a721c6d30d51390626681a89c771a5493043eb80720faa71cc6b52b35388e35a80dc93ef03bc4fb4e198a7a581a70bc4cd046d304e368929e883b184c27f4199883a06625a2c6e70de21e7a5a0c15502a22d12565cc131682054c5654a6f80ce29ba706c0531c1938464af937f2866506a706c02b039e0ae40454b3b91be282a597cb3b165d08c62c2823080671c3c0194d878e22361a705c52d28ce233a6fcc6d10bdd377601c87de9b871adc67f4d8786360acc9bb4ac38c762b0a6a3c0651b0d016e02d85c1288900ce0198d46976f0ffc31d8bb6929715d4356894a8053015c01481d5011536ee024952c9b570ab4a564887848e221a6d0c70b0a7a52926ccc823015935a6a118c5c9acf04fc0f181bc9a8f16249c04d438a7a554a69bc66d290534ce32d84809a5b552c2f495569a471cfc14f81fb24fa171267fc4a7107d33ce03382d9013d339e18d937699bb00442be4cd982f655d40c04ccb905a3b3265ed5db057a0ac48694ca982a638245344a4381e6290a650c23702e5324e36984c3046d321e0c59361087a49a24bbc02d0e1e1f7a1f5c71712ed09e61f58278990712a494788c50f6531fe249848f085931ee031809c98d30b8c6344c6f86722172634c3392285317639f93a08e6f1cdc42a4c59a1ae43a41518ec498970c84767478b8ee21e2a623c83d267530fe2508b0d09b125de4bb84fe9483004c5204c2ba5b213fa60fc4a1161a136a602c78918093056267884a97e31d1ca0b477f8f1a1dfa5f4c0f324b92076079881c96772cec29e853723992f8e358961297b34ecc72f4215897608525e5c45b17952f0e1858e0a943b00d450e4bb9892a00043c0848906992ec6015807c958701ac5614ba9807254da039c0732ae12e6638d8d6691a3196c4684b9587ea52141f94b91803205ea15fc2c1057e0acc76f4b8d893e31aa5bbc7270a192da6076943896c73974088810b023239e2476c12b024a39b2468c0730a4d20f6008800701b51fa641e87e91d0204747a145ad8b5a2342363c6c711da3a040958fca96b30af415191b0968f3c142978f069677474429891d8966f47e42989200965f3bf477b852f1df128c65188638963312b44214b0d8916120c1fa4afb8032002c06f4af3828605ea56dc6c510852b4e25093aa957302d424b4a799d8643f415890e694ab07fc53c443b94aa10ea550cf7f0a0a45d439383f894f71c74a764a779cf23ca42c48f12905712b4acc8842888311044159375024604b4738444188ce110252ad60f14aa0aac1608ee894ab583c77782a71e1505c6255949307ee0fd4124817091bf092446f4a319efe0fe250ac0c7165d255e1da8901899610b20aec72502b923c6020850891db1b1c08881191d9523a689791351062442a472c90121ad18ae315902891c738842688661046d0c46230831105e6092402192fe91bf092c17948d7a1ae0c8488748d58e461412468c7231c8521e6245848307f5217e01e83fa8ffb132c40a8ddc8fd304440858e6e8ef73f14885810d1ecd1b5e36b877b1eda041c765477b821a044c737476f80d200fc04f46d79f963d0c08f8e808d8f3f0c50a90fa8c6f03240628b368c4f0f9471145f7876a51fa2ddce5325c9145628a86270b760a9415e85f68c4f145416282af0bed16ee76c82b12299145628a85bb05420ae42fb45bba33e0a8c7854515a2d6454c1568ede89ef1c9c400446788ce3db408e8eca88cf04940958e6e888343ec72d8ec2887710ec8c79195058a3b9a21dc43b1dfa0abc77a443b85620ab48e3441b8a4e103e3798604878b0a8486a4389818e2d2a1bdc0ed14750de625581fd064b4ae4944849686470c8c1c9838f17f10c8e6268399180d0c4623082fb286207ca164c73928250a461fb87e5051b4eb49bc422d8022390210cc6ff0dea207a10ac6cb032a08b20f0c4d1052106ce06587891b3106ae42e88e9280616ca0b4c69b11e202520b1c1d9112a225c47b8883081e11cc53441598fe611020a0c18d24d235fa055c1590156058c0a0805102d24f0a0acc159028255ac0b180ab0356132c26783ad0dae49d40808e4908ca0854a91944d0ef607ac74341ab82b20504ab580ab035630ac93681b3087608646a185ed08ce47120d9c1ab01560a34936816302b205046158a7b278607f425792b92ad6350c2f6821903660b24698885f2b1e548ca2692d11ff658345c8955d03d60784066933f0c6e5172146c0ab0356) (ReplayFast.packedGroup 6 0xe748edc24b21ce092486a824b26fa0a8ca078ec2a1a7092c12490d721d20a7c87a4f4b853a092c0068015049e092421c95fb013635ec14e800d002a092412595fb013e02f400d8f4b053a003400a8249049657ec04f801b05420aec877856d21da043407e8fc0878b092c12483c521cd3d2e86982af21be15b403e80fd26891dee14e80bd0496003400a82490036239462c809f0ada03f43bd4051895615dc0284e5d930603144c44b6396ae4cfa476ce5d16c623b4746811d1e951c1e008800701b913c626186d329be324c6d881ff094e36bc96d84db0e0e13c27c0c4cd26bd1dfe7c08d6c86170c2c3bf51cd899a3f428cfc4c1074649ca8b7ce33109945363d28592a253129435c85772252498240bc81710261c0a899d5ab00164c72894cc931cb636c27a3d2991e8e35fa800c6d1098a2132485c6d312153fae36a88489fa31b4c9af800f046d08a693482289f9712b441f4f738da21adc4268e33109d2fa65f4917e968f1abc0ab8b4692ab06344aa4f47928222c27a2c4231c613c4601582a300aa57fca0d4eef86660d0c24b4eb58552512a72dc0af0086003a721d2790906086a71cc6b70da612cc93085772b424d7c11b80af001d38ce3a588410ee62a62711c3032592120c1a44e1f838e28b26eec717145a4e346ee4e1d80de4c326f6d1371faa044c7694d419ee63dc266dc74f06e2066414a45f78bee207a2d6c0470b5a14343938842801f003c9294171801e05c2415c00f1055336600794928623003c1884325801e0c921bcc00f06f106be00781ae834b003c0d24c13801e387a3d1c00f0f4503e600780f89223003c4884b57801e3872307c00f0c1d059600781649683003ca364acb801e4ec254dc00f26b924ae007892a9533003c9a54703801e1c0a011c00f0045233e29d88ce8e6f139439b4a938e6a015415c802b1526506c54c844501152a6638692bb10dd2a4e02a870d057200ac46388cb117650ac12c844b01152a3e19f93d6951307a42ae8b1d11fe16842ca8650950b18c49984a7995fe090c5b64a378082141a218d48d08620a4a516c02b00a6022a503c13f03be00f45f349f7873e027a4f4ccdb0f12316a4f2c36f2bc5278601e806503be02724e8cd4119ad271e0a192a11347120c930420b82a6082a1a6c00f069a0d240579302932b124424383f2925b45bc03e45c98b92422c76281c7207917268178e9f038a3ad2277cacf0896303a276cb4115950866007860f02990416005941e8043003c3fe8e1e802f29e400b8ecd055243ba00bc2c305563b02007c0ab001e19b40828016803b250449640178da20862007c0ab0b92003c00b8e5b1329005e08280e4801f041400b801d0da2271c35986b50dba1ae400784ed01ca03f2007c021001e05ec00e80dd13a22a6c4d184ef152513b608284ec938f04144f48c1292a71b4442448fd857223f210cc84f1092132c10c484b8996213a3cfd4bd27b904d61ce808302691d06879914706ba3f5237dc4a325991bd624f8a6889e3106424b42b3a5f613c415982b7053e467a278c4f105421d022e4c6f501551706262884a89db170427691330b923f2a2e0c10509da16fc2e08fd08b8714cc29f8f1089db041427691231f92170c89446f5820a164a376c2b5053e0adc77745af92a64a5a27cd14d22b20aa476c44f1a31e0a948e344eb8b0a3ea2082c0ab020a17542788e392ac613aa278c1050bc2179454944ef818e054c7a744eb8df61bb43c0879b0d6a16bc0008c12820b041427784f109f2271c05586f50dda13b42758e5b0da21e7c4ca86770eca05cc4f086b50dba279491a92210a5e491a4f0c00f003a036c51b49c789e20414007801d0156396c3cf80db15111e7e35b8f470912210227cc0ab0f3e13e4082800f003a396c7218e2315111e7e27c86d909e213bc082800f003a02ac72d86b31c86400435a86dd01ba58644f28fa520ee081c4e344f1820a1bec376879d09e213e43cf84ef01561e0437a84ed002e003c275801d1e8e558c000885b282a17a45ab8a071b4a27dc54244f18df61bb48e6879e89df13c46f681050df61bb427784eb298227840558daf1e8e515c3cf92eb14592786a6089e101562a2637d86ed0f3a1b4451b86b50dba27948984a378df61bb43ce84ef09d62a224f0c6fb0dda1e74a6084ef09d602ac36889e1146e2a2694f85b713ca218251bc6fb0dda1e74a608017003a1ad436e89e51f4a03f4084901a93c31314007802119b21bec376879d09f21ad436e89e51f4a41dc10389e093cb28dc3c48a9889e338bc6f6810513ca02ac27886730ce228b600b800f298202741a849e59bda041437a86ed09da005c00784eb298202ac35986730ce22a3c609809d0eca2a244f28a2d023637ea717c6d101550efe1df8e32820b04146f6ce5b01552a06ac786332899283600091f31bd91bfe1d28de2820b3fac37d81050dea1ecc00e800f01ba1bfc54041058df61bd43d98feb003a003c06e86ff096202ac35b8f4710823d141cf810514191bfe18184cf0df61bb4010800f0dfe128c1d08f45069a0d1c24b87810f36476c1df8e2f04e147ce3e68dfa9fd7067c37d86f50f66420454044f189de13ac278873b0c563faa0d9c49f0365476e25384d88457228c1154e4d874239328e6c6c10f39463629b8f129c6b29a40a98e34a2d312c442044f983fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41241e48a4a80b303ec14e80510dde092c006870100360ffc229845708b61dec06f89011222200c8788059036a13244ce82ed05d644f4768873500aa506c46392e113664d7c7e9867b0c0e26224d9c6fd0dde26d41ba879d228a1ed48a0499d8492438c006801b01b609340fe824f092e084c82480352206092c878824921c61bf437b86ef002a4bc48959291118e22ec673899c80b303ec377870108a62444401890100360ffc028845708b61dec00a89b3098e03f412490e3001a006c06d824d03fa093c24b8213209200d41a9824b21e2037c14e8fd3070a016417682eb04f644f476888c70e1a4b8445d89af1ab226224d9c24b21e2322c7e989b30756440a4d9c355147526260888113220644d417685a5227a368488f4911801a006c02880fb08a6115c22d877b01b607f425984cb25712406006801b00a203ec229845708b61dec06d87f12b1e03ec22b8a7c8ef71dec9688a7c8ef7003400f81791e9e292c4c8815113850f1650f898902a226e207dc0510496003400a8249003603ec50283c50ef6036c7b08f63054639bc929809a8ef703ec0818a20878b2814189800d0036036c3bd8a2081f70144126824f078a03ec6c28a0b097e125c2538a1881f7003400d80db078a03ec505877b897e54f21e2c0fb00a2003400d83990626036c0fe83a70ef60eba1d3c3c521a50c4e12582491ec23d8c1508f6681f701441898d8501f60e648ed9271075d03ee02883131b0a03ec37b86ef0e02093c50484c7122228642538a0a8627003400d80db062612cc50c800d0036036c0818399075e476a189c00d0036036c08181fd0dee1bbc380824f12020e648ed8313074d24060fe80fb0dee1bbc380824f14120c4e2638910820707f43bd40fb80a20034126824f00360d4c1c780fb01b607f408184bf094a125a081c353071e0e9c8ed8a0a81f736147b29271074d014605e805101f62d3c9688a1881f70c4c08180c501f602f42658901257226cc4de84a5147526ce07d831302060314064838f136a4e3c4d98457035a03b44e6c0f113f526ce9c784cb017a092c00a801f049e10bc2168fc51036041c07681b91d8a26cc7a589f8936b005400d80fe920307fc64589bf1be22bc41758d648627131c08180c5017a1bbc125824d002a0924189814d18960e1c95c92cf25a235c2189c103018a032407d8051017a1bf43778249062624040738107271e0ebc47d92d10f3a235c17589cc92033f8407d8103136a031405e86fd0dde005400f89010f3a4b444eb89e71f8a4e3c22d81b9136639740c68fba93cf005400d840701f926d626380150492006c46b89b501fa0dd484d49b59f7e0c847e7490180a2040c06483af06270e8c5a784a50625040e0288a050206115c5104809871a346a081c0fb0206286c40484c913ce322c0768fc49013040c50d80fb1be24ae41cb90f512020eaa081c24901f6435c018824b21d237c40288a050dfa1bdc3778701049e0ffc1a984c71b2a24442178103118e22ec12b9377221e1c5488988390f39040e948827d04f6442439a81030cc244342ad8ec481f7014421c80fb140a2024a4c8a20901303ec21c824b049e26d44f381ff036a13246bd842f1312288440486f7049a1c0425085f6936b03ec50d80ed043e322c6d28a21097e4ae4480c4a7146920262258a1e81f710e407d8809120209341278249142626d424b4c4b9896438418c90fe98970c8418e90d4942737a41908860936b03146d389dd094a29f2480c0fb0872202448080c50dfa1bbc00a879d1b4e26d495c49cd98963afa480c0c5021a041c48086fd0dde093412784971b4e1e7400680150492284c1908ebf139a01f26d3c4b31ae3129c4e14a13801a00547679131139b15ac04e490183fe07f447dc9b301de273246fc015029a4ae2404c0c900a202f4125800d002a092424184bf0992131c645831307560bcc6018bd90ada0272189c0bd169e35c450941ad87563f0a07dc4390496202407d895700a22d3c062824b049e35ec4d98249030a06b44eb86cb06260fcc0b781df13a6237c4808107044e22c496f88fb085e203494b49019aca4ae447dc4bf10a7131c1d54313818a12b44ee40fb81f6079c21c824b049e240207dc4390496093c480805110122d3c06289c101f6092c21c849b049e35ec4d98185035a275c36591f306420c4c1e183c910a6078c74b48539366041c11388af136607e437e86ef11f6369c6d28fd31f9e214c3ce84b710724ae247dc01511f547ce00a8249003647ca07dc249049610e41278d7b002a006c1e583cd1d7e40dc0838fbf01f6078c6ca4809817a48c4a6c92d1101229643f98aa6a3e73afc08380fd1f7d3d2e125824f0d86522c10d81df18b3120c2164809817a48c4377870125a2536440486fd0492438c190899d8f3a4502028cf4b00a11dee25f84a5257101468f9839900a2476c8694051a3e61dec4ce939100a1267614e824b001a0054127824918b11dee8f9877b053a014422c83ae80a3032414e800d002a026c0289263097e13544ce80831aca4ae24cec0bd1cba4b744ce4051818a02f42288051138547ce14e800d002a47cc909877b24a6026c4c480831aca2884938c4bf24d3135495c5263853a11ba929c4591441484e14e824b001a005412782492426316662c8d7b0135484e26481ff053a53e495c51f3a1a6) (q (ReplayFast.packedGroup 6 0x3ad246fc03d1a8d214e4c48e3890130b64537476985de578202dc53300b51d4e2aa8c1c8e2b0a743a94701a9be4bca20ac4b908290f16222931e874f1344b0d43798db2238a185c7191731093e2588b86849b1b549a0830b102d092625384c522de4d620d1c3bb03464f920c8c24d049e40a20c0c05d2896451ca1a913a82d3133c24b401f803e02aa028cdeb1b4a0d746ff401f80a22624267801f02d23894028417187da11a20b4c051098a262200fc0511312131402884b32b1e262400f816902e22a0467e8a610822558c9f38991074e2cea0b8c6ef0e0256045194169872e133c51d41039f161f3c7c7409b8da2213a02cc6051d6101460b886fd0dee093412786d100a21314253935928ae092424b87150f6605a41d1898680a3026c3688379078a1bdc006801f0e02040c38a84b100a2207c332866d0302064402c846920791c5604d86d106f2558c0b883c50d6e1bdc377800d0e02210441f8dcb10b6201c38a86652b09026e36883792ac605c41e286b70dee00341268701095a21046e5885b0136040c38a848f0bee19ac32792cb0bd51c563688015003603f437e86f7001a0934127849711be213c1a88df51b0a36943d98a2f27fe23ec62b89f71449026e006824d002a093c69d84c513fe125c04d83508493093412484a7068e038a1e2c8530ed21bdc38083c50cae12c432e881f10121c54028485383fe24421f9c4a907e5202637b870124b2207c32b48038bea2d1a1e2c1ff07891dae0ca8a4486b30d741ac91928cd3031410443c589a24ae20c8c19110a626920c8c1911012294210ec6c50439016602c8a5c81c7131407142538c3e526a071c00d049a0054127801b04a6129c4c48497000205343c0934d01c5094e4c5825309be28d433484a1094a1dac1e289af049229644ee8151048626723b5c2530ceb07c426f4669849a093c4c184968a37090c82443c5801a007c0f5817884a7262c26e84df094a12841e282530dde092c38082491006240450c425384a6146c22c86f70dde1c041248a590fe6208441683cf154e19d4334876b103e462a28dca5913ba05444d74253801a007c51a95c90496092452c8a1904a6413c82682a91d310f16377800d003e1c0428d8457275e200c12489b3136a0f144dc91030636438a4dcc249137a26e477249bd86363c0c4dcc1d1135d26d68249061024e3ab24d9c015003e092451a89af14b227743f98151154e267411e8aad140219940de8c92933b40ec18d903692033f6c480919705463c0a27cc4f91dea0a8c8c7451b8496092428d498b80024ae425286ef001a006c06d86fd0f3a262c7c78a35018a27724c8c6f70dde092c0068015049215ac3b281f493170e6c51a4983801a005400d81fd01b60532488c4c3094e4ae2480c2b5053e3bca429c98b02ae260a3cdc1d31d2901ee37e86ef049a092403d879b069d20260a889d28ef7092c00a801f049e06e46c481bc8ed31b4c00a801b291208dc26680fe8e2b264412189c286f31bf437b884d06f22122081c10313dd19ee37b86ef0496003400a8249013e1da4333ccbd2bb643bc15190de885f3bac6af437b81de53da1bcc4cf0f6506460a98155138105c6006801b01b6067c03d412f82ae3d42081c23f138503ee35685752a610166525843d1321014637e86ef001a005412782490036014407d805906f21fc4081812f07ea05c425684a101b63d847b3879d1ee2288418d8f6505de20c47b7412f80b2132c1bd810300f2014450f812f03fe064451c838f001a006c52c89892572036c253822587563d920c8c0fb00b20dec265824f049601440818079143e04bc6bd800d002a027452685e107360644601856d21f506461d18a4a825f092c127842d030a10bc4f6812f101206440778a4c8323064411386cb1036294a097c9ed049e28e448082ff097a0e3c097822510f50dee081837900b203ec0288249078219ec04c871506f6092c006801f049e199c0bf877b090610bc32e842c86f7003400d824900a201641bc871501b6040c07d867b0132005400f837b037213244c4856b0ade300c48881fd002a092400d80ff0bb20f2c1e78853257126260fe84b325710dee02c83790492092c127842d27ca13241bd47159ec20f2c7b3467b8206003498e80590496093c081800d002a02746bd837904924f941bdcc8b06f619ec07680ef147d19ee124805906f2092c12793e519160dec4e689ea86f73f141e58fbe8207092407d824b00b20be41bc829d00a200541ff81031ec23d8c7b38e6f0e2a0f2c01582591172257c9488dab1ed64cf47bb410381f60164124824b05e6003400d80db0cf62444081837a92230e8c53e4853842640f233dc1fd0966040c33d437989960de23bdc00d0036036ca6680de86f7092c12483ab05e50de61bd805901f60a7402886ef049600341268701049e092400d83ff085e10b41bc80db1ec23d8c6c28f671f7a181c319862f1e9e3da47a98717181222e4460895f12264a443ef8f6b0a5619821bcc24b00b2093c21781fd0dde00341268015049e006c1bc849709664fb233dc85325710dee00d800d00b201447ba80db02061dec33d84c719163f4c1bd89ee920327b40768a388cf7006c006801502e2040c12490e322263804126824f0cf51dee00d800d002a05c4081824921c6444c700824d049e132433dc4970426) (ReplayFast.packedGroup 6 0x3ddc31488b912be09fc1a980ff0e8118a68258a1d04ae45244dd80ac8a9338142a480ad0e620c3c1908f7712d21694373955b142e4d0c31495450a4d1cc62a480ad03ca44fc152904b006a381449788b912be09fc1a987310e9b1ed48a347318e9a1ecca0b86e90ca626ba370c52b28e918f60c09105009a366c8a4856183ca20b489f429f8e6a1cc4879914700ea0b4c9764181853e43942b0856503023f54031804d013e079489f85612876452414f90e505ca279a117c0ff045e2ae22b0ced3053e43942adc12b023a44dca9f8f768a9f20cc88a429f83023f540f2829f1da603ec879913f023a1f047bb9147015e2b3214fd13f053e0b263e680ac853f26dc14f418183ca44fc0c081111da6158414fc7d9226d06060c090e503ca44fc8258035059203ec879810b1eee0a7c227d2f922590a7e02080fb21e60adc57080ad19ce22e49bf805b226e25a46798727053d0606395804d1c0a04447698181059e019c57c874f228e042c7bb888f05c71eec056418182223b4c39581e5227e43cc6d988cb123a0604896805b226e15844b4844e8303153c171911503ca060489f42e385ca1dba164c1111da50796164910503ca3f5417191372a6a113e0858f7685c707947ea82c902324412164c5630592113c76942c983ca0b24171442182263f52164cfd50ed20b2476942e380f237b2164d535020e3dda0f2c2c900c601b476990f3084243940f29105000e0b8c56c80ad0ac626243db914683cb04ac0f2913685930b2487285632a9618bc8a4852305ce20bc88a45238ac61db21c5c11f226d0b2616490f320a244141c591372a6a157c7bb811d1da60b74020946087170b248799051220a0e2c0958ed305ba51da1c5d051220a159c4e042c9871644b4a8682c9226d0e2e07d910507163b4c151871d1c0a0b2489b95350abe3ddc29180ad04ae22e44af8dc706a617bc07f86db001226ba291c55f2645108607d910507163b4c151802b0e3a001c03590970ac62224a3594ed2096452430381c7079304ec44542c981f644140fa913f07163b4c151852305da44541e4852b0a6a44b48be83731112196c31d914720960b2484b43c983ea44fc07d910507163b4c29182ed222a18f4151802b00aa022c437886d1176257c9bf952722920f2482594850a9a44b47f28dc7230602bc2ad43c983ea44fc07d91050a460bb488a838b1da600ac02a82a30c7a022c436937f10de22ec1e482590dc21c444c080ad06a6108489691830b7e27ea31ec1d51112412a2d5d3db1eed148e0fa913f0ac6148a2adc3530b7e3ddc8a38c75214202b22aad383228d148e0fa913f01f644141c58ed30546148c38e8e05141e047c7bb8047015e16aca768509004616742fe86a9268e45f48968fe511722224317904b0a4b28748a445238e3a14d4a72912c8717018c17794dc83eb03ec88281f51eee02bc41b87cb01590a7e0a7911483eb07d408f8ed283eb018c2b2804101f6441404f82eb222a0606a1d814f9062452207dc14f1da603ec896818122421494020854f00d20e34128827503e9060614f8181226d0a7e1c58fd5029e3b4c07d912d0f8e451c1b9855b0c7906061c58fd50072053c76980fb225a0a7ca868753227e155449788b912be060429190968aab0c3c18d8319015a3ddc2d39426871703ec896814f1da601a41c6825104ea042c7bb803b023244dc2aa931703e9095689b950d0c7d053e0a78255227d053e07d912d0f9a053c3e080ad06a60e2c8a3463f82223f5212ac0fb225a04447ea950d03f704ac89b414f853e23e44af863e81f727bc07d814f1da614d4298913722420796a9a8a04829f03ec29589ef0e7e018414f814f224200e438b852d226e503c88a81e5118e22eca758ce70b8a549c7bb80ad061e45242d38b452501079613f81fb29c60d4c7ea909700c6251c98e414f93de1c7407d852b008253b4303829f263a503ca1d8889212e44548a4904b006a04ec0e4888a81f727bc39f8061053e27e47698255226e03ec89089b72a6a02b47bb82571172257c1cb827e81f727bc4fc8ed304aa44dc2b6850f053e03ec0a7911505e2079405249f9825644dc4fc8a05823a3dda4fdd0a1228d27e601589ef053e54d4890871713f222e4487811119ce4ddc6e48fd5015a0c3c2bf89ec93f31cfc030895f04fe07ec1a98fd5015e04047f289f780d651ba4f7c7d7227d18fe015870d11720e6c9bb425584aa18f63ec913e84ab0a7c5d28fd500c604947bb803b29e222e44878ba92242159c57094dd015a0bc43888ce70636445401a825520960f2ca429148829f053c8258c09117223049bf891318ba2ef431d860703ce19f20a7c73f00c2281c463891928362edc62e40fba25a503c84b8717053e380c7039115014651e420188c71ad24b8445d863d0c7e2ef46e48e4b029e176c07d49eda7ae1e84ad080e093d70b1476949e7906244524ebcf5d228e445415d90e50b52274e3da80ac939b44148288dec9387047c47e8f771cb6412a4e0c12b1da526f6003930c937302cc2cc9180936b12cc56d49b38e361c6441d49af8a1253b44d2c5a10b2a267630f86a88cf31aa4aa286db0cf1264600580070379262e01f86e293131d0cae04987899e21323b5c4bb0ed5082e357820a8eb3055c3ac498383fe56ea20ec0370839244629c8e1891f70e4452148e380aa))) (q (ReplayFast.packedGroup 6 0x52942ba86ad0c1216ba014c14f21e60ab402a804d224200b4014890f122a4dfc439808b0386073c0fa9097286244b45618c5c805300a489680492862425a024c029225a0794872814f21e60ab402a804d224200b420194e312b209ec39c938106a6451c85080ad0066160c7bb913718d2543431f910480530794872814f21e60ab402a804d224200b470280a31b8e4a4484b835307fe07ac48f88730052022c82581c3009204fc46191490e265294303817f07be0fbc0fd81f583ca43940a790f3055a015403c8fd51bda07d40888569131244120fdc06b045e06da0f5c14f21e60ab494883ff1b8e0d4c051909718ba460c31d81eb015a42843a08e2115d907ae364804d224200b47018e070e1e25dc9c085f5129507960a790f3055a01540269121005a380c7038717032e23f482581e510de21b497088bb12be4dfc6e48bbd0b8a0964a9386ad07860f1c0f5913703f654348968dc7252231748c182ff0802092e2fa86c90aea0dfa0fdd1490e360c3c02691211b9215fc5de937f12be053c8798717048e138c7018e071faa07d4a5580ad00660c543c38f77142e4c5c896873f1b8e317442a835b0bea24243f141f5a1e6451c3a0917283d701348908dc90afe053c87980fb220a047c4678f77015a010c547842083cb053c8798055009a44840cb88fd20960ab421c802d00f238340459097038604fca18912d03ca44dc6f689c3001a1dec5f3863b123231720f2c04d22421c5c2b481e504b2549c1e09149250218ccacb41e59182244c4b28dc8832f0134890852b0a6244b43a39281105e45220a7c04d2242053c16e82d71da644140cb85310a760954896419783ca412c0a782d121ca0b7476982db222a0b5c882824b023a3ddc0f5886f117607d40cb41eb822238340f541f5809a44840a782d121ca0b5c88282dd1da604747bb802d05b6445414e8d870b8a02b418785a713da18fa0f2c04d2242053c16e8ed305b6445416b910505a2439414e81e5118250ac0888fd5005244b4a868196805314c4014414faa2a053a0f2c2b91811053e0a78197a26e3b4c09589cc829f053c7bb81971faa0794086913683cb1da40859104832f053c7bb874920a2246c8829147024a44dc2b689cb05c5053e01d856f29410136026814f032d05be17782e9220a03ec872414f82de053c2b28ed2829f01340a78197911244fa0a7c1e5226e053c87981131faa01b40cb812b220907962ae816e829f05bc03c814f21ca15740fa414f829e01343958dbb05be156c882414f82de14ac026911503ca2a4c88290e50f6a3ddc19c959d029d07ae84b8e5b1fa907960b7855d03f5065e0b78197228e0dc42ae913702263f5408f85aa832f1b8c0b7c04d290a4524418804d02de4394318954a82df4454026804b032e05bc87982d3220a18c4a8882c882df44540cb80fb220a0bac76980550e6a07940b7804d009638140f7863122ea544405681f503d616942ca85a1028604fc7bb8679212e095c63a912d1c2222e20f2c197009a38140f290f301f644141758ed30a6e14fc896913703de18c40f59175028616542d0867883cb0b641668ed2832f065c76981e521e60a7c166c537089d0a7e0f290f3049605bc02694852292012c0f7863122ea53b4a888c310dce1ba434086b50fe630d44158c1083cb01340f781e5032e3b4c026804b1c0a18c48ba94ed0dce0a7c29b853f225a44dcaa38526853f013402586312a2202b48ba81971da6015439a816f1c0a2b440fa81eb0b4a16542d081431eee19e412b912d1172384409f909683eb44dc0fa8dec83cb065c769804d00260794896806f1bda07ae0258631150a45d40bd83e70b4a168410d41e58026015439a802b02de0134a4291490e1214dc5688731226e07947ea806b212e384445c956d150907960838f770b4a17aa0cbc04d03d602920b7c04d053a05bc88a818121ca0af41528ed3101243ca0c0c72b1b7505be14e804d00960b1415d82af1da64394879898b0e56552c0b78270809b013488a81e5106644fa026c181220a079489f804d0e660a7c896404d83024414702854921e60b4c3148ed30a4a4394026872b059a065c0368f77020e3f52292c54921e6060488282d30c523b4c0f2913f0a4a4bb48a385610dc71574370c7bf226d15860c091050a9243cc16986291da61494976914703ca44fc15e85611eee2b844e9452583ca44fc15e904b00da01d40388fd5225a425c29b81131c3e44dc437855d117651ac2924629808215940f886e28ac30604882854921e60b4c8258561229250ec7698629125e387c08390971faa57ac4f24629830244140f2913f20961b8429f8891226e22ec31446e18a560b4c29b912d10e253ec6d68d35212d18f631d8bfc8a93079489f904b0c7a439415286e11da601543a78009000e011c7bb85492292287445c895f04fe041c1a980ff1fa915263a780471eee18f487281e5227e0a942a486e11da6412c702892f023e387c89b8a89212d24be0f2913f10de22ec31487d5226d1d3e3708ed30e9e3ddc2b091490e4e18bca7687b58aba0e2a3a7c63d21ca079489f86e11da61d3c41691488e9f079489f87270c5e14342d291370e6307d421046e1830244142b294728a9318f48728181220a152476982eb0dc1152629581e5227e0a9413a80550a6e14fc89691370a9200240038047145e) (q (ReplayFast.packedGroup 6 0x2da4076839711450e2e27384e910ed0dfe263958686fb111421f8ae886cf01bc8be435b961a56b21a6c043189e05ea18ac39f0c490c4e36981af046d092e39f8717005a3774516886f10da4b8445d895f26fe37242e282592522371ca3e8ddf0d5a126c17f83b30812092a186c6b70602210441d8483095a1c9c9e985bc8603168c46a42e383fa271c35442df804605e40bf80cd0d7d0b4e24592bc85a30b441698ab502ae2c42169c15102aa2dfa168cb5f15d6054c668424983d2109c235400d801a0922126c00d04990b360068e5a859300345b142c1801a205a155c00d1c650a7e00691cc853300347e84295801a3dca149c00d225109e6006834c80430034010400f801a003a135c00d105509560068a56830700340c141af801a06ba0d2c00d034908be0068c1283eb00343d140f9801a03e20f5c00d16ad0596006816483cb00345a041b7801a2a6a0ccc00d1255065e0068a98832300343814023801a008a0b7c05d29290436a67883e81c700d41e4401f8da65622006c00d003e29f203dc6b30cf9006e7f0846c801b00349e580e2802b563400a91b905463cc200ac2bd054a3bc2006c01f14fa007c556800d07461bf437b87b30b250036006801f002a277411f8a0103fe36c400d83750b25006e1d484a303210036006801583fa12940c8400d803e1bf437b86ef001a006c4ee801507460e943ce8a3501b603143d98d40802b007c4ee800d0036286433d8015146a036c1d480c5098236149348312802b007c37e86f7002a006c25183a100f6291c2f48aa30f6603fc9ef409b899e026a07dc45726510286130829680eb1b04421404da9b63354424403384ce3362014c2fb007e0bd2008c029227e153c014913f009a4484008853d1da614bc89680690a5607c4a388e45220a3ddc05090e501f643cc3aa810b07fa3f52008c029002200cc89b401183d60044024c5e9015500460248ed300ea44b402b8011009a4484016810d0116070c014913f0e66065c88287c90f7a07d40569147117222ec5cf895f21e607949488e1102de0ffc84b8fd50cae06da086c029227e013402491211da600b443792e1117608ba03ac55103d5016e71d8236809307ac02d802900671f5489f4011802202b402480331da5012602490f3053a00a489f8e0505860b1415e9105222a09548724033802202b402490f303d600cc8a3829d005244fc026912100ce01d487282b70576441488a85590ad607c48969137112616fc7bb8dd5021a243c7ea937f06de51147a2805f212d01d600880ad009243cc14e8029227e38142d4888f0e4a00fc0ae91051eee09c45fd833305824454ad48199021638c41be8fd4809300a489f82b1054a0aac76990e50b524412019c029227e0124882803321e60ac41528ed30b524392019c049220a0a74014913f1c0a00cc12a8f5d21ca0af47694049853a00a489f8e0505860aac15b82c11da643cc8729115007e2fec14c4011853a00a489f8011220a0b0c15582b705823b4c87990e5222a01247bb810b0f763f5448d9146809338146de8299228e07ac024805b8ad644da024c0290f7e44fa008c29d03d601348908029227e1c2c00890f305620a941578ed321ca445401f84e103e215642b58963229244b489b8fd50b06016c08689191eee4b8419c9403083a0fa4825401183d600a489f801121ca0af47698f5d0ad61b848a34011853a00a489f801125da1d32019c029227e44544eb89ea80230a74014913f009a44847028011000e01b403380751faa3b4c89682c5222a36d4135833906563ddc66d8049006509ae6da826b04de0f6437386e906ce0a54186819884ab1c9419d8ad904da002400383e507b214841b386f1061a0664149422f973615fc0fac029227e20b43eb87c90f7a452488280ad228e1c84a558029227e0134890830f0676439415e85c483d700a489f87d5226e02ac36d840510990796014913f06a60dc447c90f2832f00a44f7416f80c2231c48c8dc701e251120a7c1e722650476385860c8093521c8a3402980523b4c2b7876d00523b4c0a7816f21e500a60a790f3009a44840149115009214c429d912d226e57cc88280fb21ca1c7caf44049805244540a790f3009a448402490e501f60a8c88282ed2be644dc08f8f77023a451c0cb94e5225a16fc6058e0b06a602b419f83a8832f1c643dc80ac823b00a488a814f21e6012487280fb220a57cc89b82ed054601348908743161e4e0c056876d0dd2233c2ab890f0aa644b2024c049212e00a488a814f21e601540269121005a54bc173904b038e065c88282a9011621bc9708301229209e45024049805244540a790f300920474872871f05ce065c88288e30aa9065e014911518d257cc1c58f76823b053c8799431225a00a488a81e9009a448401680fb0e2e0a8c882929105da57cc1ff913708d6047c08983c11eee3f5412c80af00d64ba2024d431225a00a488a814f21e6013489088c711964b8448e91830092439407d8dc9220a176caf991368093231c970814f21e650c4896873f030a00a488a8055009a44847018e072a5e0b9c825830109f6452438782791b8a02b47bb833b023a4412014c14f21e601540269121005a380c70382ad03ca43940cb8029118e232c970942b123a022c0e181d5039e412c84b813f2862230c896914918ba460c38986c92702) (ReplayFast.packedGroup 6 0x391c05b822d0dbe17a433e86b50b26400440c86a90e7618aca51861f0d75186e366877e8c2f556c8ba93488c2b1584690460d81da04cc43d887d115a240c8688b688c1312ac2d545f781f2585a2ebc45d0dfd172e72b85f6872703b425e808307263602210cfb10b721ae40fe86d10b2640040ad89b90842558435445ad899a3e0411b81a101f116ae35c857724c2010c2d4c4c9062602bc9af45618d9a15822c6c4b1052915863d580f322fe4bf4584455b8f864d82278c6d30986129c3cf84f089d31d4427445438d7a06dc41d44e9a5e214a40378d6089cf1af441f883b090a1e4c3c681eb05924edc11744e58bfe1fba00ec01d0155138e0a8844b2539087605e814b043910760498bcb011a008a204c0cf01aa008a200c4cd01f208ca006c6bd00190fbe0b292e683f312cc36285ad043a012c5ee850d0e4626d200ec41d0802181c00e83ef03f210242a189d8881310742008607003a0fbc2a1841d0b261e942ad9001101a15844e781f983f2007420441f989ce1b2c20086af083a181c27184e909ca0664800880d0c86252449f81f91362185c69d815714b5139e2ad841d0b1a10746d880e7080213942ad84e7192606146ad86af09c613a4800880d0c92252449f861702a6055c4d08d3b149d16362c990010f4a20342b089fc8ab70fbc2ad841d03322a322adc5d502b61ad435b855b0bae2a5a2adc6b50bc62a4220eca6d0ab627c453f95630baa0074539841d01e628f4267809b0b7a1e944068560883b0074539855b13e21b2c53f95630baa0fbc53384e909ca139c2e68de1126e297c96f841c8ab729fcab185d50802007453984e509ce51bc9c7818501ce356c53645418c0e19f2200c55b14da156c538854113e2100433989928a830fbc2ad8a670bbe007453986c909d21394273946f271e06140738cac880300742ad8a730d960fbc5338401129a24942a08a6c8ab7156c359801d0da2164c0cc90010f4a203436f85d50b1a1584555458d83322a922b0c4e909ca139c36485cb2b26190a2a1d5770cf9108636d86b9295e16e40fe859313721cea1efc4bf2c5900762d5866d0cca138c21085a90c12007454a899f0a86248c49f8a970ac2427c6e189c9295e1fc40a583de803b18242d485ab0cda1994271801d134e150c49189030b1a27542dc80bd0b1e1e046d78aa88b1b138c27380c70d62163200ec5a90b56138c274801d0d5a18344a1861702963ec42b089de8c1b18242d485ab0cda138c2738925124e150c2c680bd018e16e44c246098b52108433283ef15062a2c546801d8d5a16ac27184e909ce36bc6e187810fe200722d4c3ef084218242d48a828c1310842f185df1521108633284210b56156e0cc8aa8884310842b08943124a19b41f7855b151a26c42f385428ab725144558943124a108433683ef033e156c12186f5144e18242a1455b89c613944cc85e70ab5158635785ab0cda138c27486170c2a054c3f88dc31361108621085ab0332277a210c6b50d9e18342d586b5295e052c2dc80bd052619b41f784e309d2108430b83df0d061fc46e18a03151a26c412087f30a86158452d8921071a22b4617936114c5108649e89330b560a4c35a86cf0dbe4a8c5528a030d9a1082306c5d50dbd18262f38a268b570fbc53385ab0bbe29b22d5ca6d0b5627c42d7d46f0cba195a2d5c66d13260904336899307de299c36786cd09ca139c2a08921115a24cc9b085cb14be1e9446e45a98bb62a1a2d0c5790321162e2c0876486f34e3c1b983788adb4a8cab1454189c613943ad85dd0a811426a0b930d0dce001c284429f895e4374066926101a60a7a2a1c4e309ca02142a14561810a138c27281370a86241443f401d8b16007430a455b8eb615022aac5eb2ac5153e4de85068a93123c24482948a4b133c14a44fb8fe62d1a23dc381086d0fbe23d84fb07de271427184e90cd619c433b8a7314e2264c357824302a6185c4a2889f11560f145348a5f14fe126420143ef87de11ec27d801f13e113ee0cc84fb02b61ae44ef4521a89229a227dd001101a06641f784e309d213945018c9302b619c40c286ab155219ac33b8aab136219240a98949127e185a270c6b70dbd126e25384c31926136c0f4866b09e111ee2f485d507de11ec24d8aa50bd22a5c2c987a50baa0fbc27184e509ce138435880c70b1a24a449985cf01ce36c450144e187de280c14989de893729fc23dc6d109c6139427386b7033229ac53689f108221344072824f138a1e9451186b10f12162c49489331c2a173a227c4b30529108627284e701de173220ec4210c850fbe33586710cee10741f74421901a364a20ec66b09c613a420e893f08121084227819908f6271435781530c2d11ee3658401129e22dc2598295096e09046bf444f884219c40cc8a70884319ac338841d081207e455486ab0d5a2a5c1c5c5e902b507e63658401129e22dc49f81f909c613a41c5847b155229fc6bf8617047a052c7d889de883b19ac20e86cd0d962a7a20ec94908021026555819914e5100e2658294880313a4272818d0c890fbe27484e51352269c36583ef1292190ca81880d1b26263a1f7c4e3127e26c41f786af130a51340a583df13261fc46e143ef89d226c435b893f09c618543f887f31f9626321f2c4a127350f7e30d86850c390f262058f10878f0cc431343c3818e)))) (q (q (ReplayFast.packedGroup 6 0xc4e264831291cb1c64963431586060c5246ec3a115a5189e8b8830309820e845dc84a30c4d1c561a9871491171cfc7084035806a222a276c1c309d9060e2598182919f158458148cb82a6331a461c3970736313245ac39b18c10cb614e832c91470bd417d803f01392236000888d17710f2639e83c88e5b16943964345868a0bf244fd27d19cd1dd61d0830309461dd2449c02f2231224600089bf111b1e04a90487d8fe62fba313c627068d21de38c936e8d2b1a54a2a48718922052456546d58daa237242cc111203d215612e8995254920ae17d85810ef70bec3bd82f2902f3f4c88181111da11dd6731877506911ea607687a8901f239440782af2bdd203e86f82a121dd1fbe03e87ef05760a848d847efa40a0a948ce478f8e061e3a3f1c1cf1d2d1f0e37393f6813f0c0c943809f007e57623e0d1e10f6a491c3e0924e8f6b1eec3e692488f5303bc65847a384024c423cfc7071c891e7607680f115891dfe3ce877f17a51e7607780f117691e3e25492948d2f1a5c6fe426b8d8209aa3c3c22f04991dfe0768c9a8ef71c7c3b24775808a4eea3aad123225e14bc29b911900823b2a1afc20106bd1a2634480d1004505a618181688ea312bc930474f8e7a1c5c1e4474d8f1e55444da47318ef202dc2be437d86fa1cc23a0cd97109d1ce665880ef17751cce48d84368e632bdc2258cba8e574fec6664709888a306221bc3b5086d1c0e3cb879103211a2634480228dfb1dd4488918d24291a2656580ba8adb0c0c1cf856c8b834be41b992c88adb12bc344410d803a13f42b6958f0d8a55ec3908ca5251a201c3f2944d094e0cf41f1897503fa0cd426084dd021a0dac2e04335866a40a22b6c4fd003a51340cc856c85130a2417b461b8026001c0bf456d803a1b1427e888d19fd13f627e861b0ada2dd411f8bd68adb1bf400e84fd0c3602ac5eb8241160e5604a8e856d2b1e5594a9146fd89fa0074055861b17ae0904583958119925474a2684b32b1e07942928ddb2a46565c678867703de1bf43908765087e39a40b9461b89fa1c2439580ab003a186c33b870324b2343cab1865701ca4e3ca3783790ce6394c3a5955f03ce0c347c8461b815613f400e87090e56067c30d472b96ea090c583422b81de08aa08ec03902391c4e062868e89fb1c4c5ba84fd01560074368819f0e06319c0628d210bc21cac5eb868f0d9a03bc1bd84b71afa21ec427868722851cae0f084ad19921cac58392590ce633c40ac8d268e5707842568cc909a2067c633849f018a1b440a8844b0412229c4528881113256f40994713803a13f4387c56d0155186e33b85548c2b133442944fd8156007468c861509fa2f5c69080ef0da21494ac1849909661e9430d8b7489fb185468c80ab003a13344298b750d62031c35b8525049e12646338d2109fa35b230acc9f0e1e346430a8bd68e1f327c68c80ab003a1adc208824f16ea06cc63347098822007237bc7ab27e90e663f581470c0907de3d58b08803b00740fb838d1a5e1bdc64283991ade312237fc703071a35bc37f47038736319a0acc3b3087e056237fc39d0736300202dc1a102be016a37ec397193d07de69786f7190a1bfc5cb80c51aae164c3d28d510bc207dc5f9823f0d9a1b8e07786bc83ef007437b8c851aae1bfc5cb8d2f03ee1b8c65b41f78b261e9406282ff0dfa07dc5f9823f116a35420fbcd3b19ca400440685930f4a324c92c818503ee341237fcd57003a55dc69746fd81ce03b49c78bf28def00746ab8d2f0946164c8009081067a1bc6afb8d96841f127410746ef8dd64c4a372c70727691b8e36986e18982101c30ed4bd09bd17c6080900c8b8f007c33b85ea8b6b118c1d4457393361aa220ac27706c210543d2880d0b810cb62d8832d0be10e2e1958337092d0cb638f85c681f71bcc37c87b31c41007600e838d073634bc9e58c84803b34bc0558b290b6a0cb407d861d17e616d435a859308421e945cb8d51003a0e2c69f401d8bc21b340778085003a1d6c6c0887b10fa21fc44284711266220c48289710ba2151c3ee85730d0e13cc3c095008d7b35f495b837a8c3b2ca42da86b50da60a4c6d88b9701ce35442f086df210217a46428d3f1afa0074343868310f624cc8a685d08b6b1b84697432d9a5e0cb45f980fb0156164c800874b196e03b425e86b5165235446cb94a30d9a1a3c2f08779017a36042da80850bd234fa196c0ab0c3a03ee6978d4b165202ac370832d01f62fcc35e8b97018e1ac42c987a51aa21f4407786cd26d51af621080aa81f702ac59486e1065a0e346a586d30526130c64994df172e137c26e80c70942128c6728c8501c205441cc8f4f01f63122196cd4b01560cb45f9859308421e9435e8b96865b352c05582931b622e5c07386b1065a42046a887a919090cb665b8d4b01560a4c5cb80c71b62324c03584c303fe0cb40d98c84865b02ac8008b2909464f2c26d83a5084e1064624860b065a020c73746e1848609045cb829317e51afe07087a11e991af60638d510d7703bc30d84710d1d1aae43d887d101e220c23a8d6c8cf7029428a46798952172a14fc6b9053d001600288b8803b0214ad94005803a0012322c01d0dc918fe00e88588b5712bc2d5460d818e08fc30646298982128c18194e722e11896041839d1cc9187635a81ff0da6130c6d88c932746) (q (ReplayFast.packedGroup 6 0xcd62f884a5067a07f4ac7952325a251341f183348be30f043628d3117b6328c68e80ed0ce619dc9fd8d2b100a344c30b84f50be11b1605583c103074b44a8e958f2a461c8436281fd0da2558cacb9551100e060c3f389b912a500ce18184a9130600cc1a34455a56613fa14bc4a904ba3674381829682e312a422a87a312c60ed4a54828f02e1262649b84fc8e731ce407880ed17d5261623584de87130e246304317907a3912113c39707360e745fb413382660c5c113420fa4ce083a4c0c0650371085ea018c1b042d25de39886a885831e4c3c682c092eb078cb04416d82da4bf4408497388960762465c91d11f2232a119d30d090201bc11948f982a205545b9443d831e10f2274c4e90cad058600c846102c223e24b1c45512c5251e0158946869f556c1a7456d895e15b24b8c6cd17d10f0e2f283c287030e04ab947618d5e5882155c2410ec1034624482aa8177034405d424b8a62092a1e1c23f07851fde2ae89ae8d3b03bc69245f788b6248a002c037048a001460445b5a48e487c2c48fa2834f069c4b9440189b616d426e41a5a40e0c6c8e2405b82ce016c0d085f70349016e2668401046e057c02d869d0fed150e1d9843f0a8518de3f289da88271e04000841286af0d5c31b8bae92d3187c2094963876a0a3c0b087a384061e8a4aec1e728dd0a1e14382f892b312ec57b494780aa0a8c71f827a91ab555c46a485f807e217a3f1c1c90fc5235602583fa919b098cae343818702544c7f3438f871e4fd237bd6090ec910c60ca8946866710c44f9433186660cc42d9439187221bda434d26b05e5216e06380c518a9191666f851119ad12d6466864485f70bec014931c87ef13a49d28e20860b11741fb423b896a08ea05dc305017508ee0ff84d101ca195c9c7823b28dd204625e92ee8ff7528c37392ce85630ac47eb45a18b664ccc28085a08ff31214a5947f7890a05223fac00b000e07023cec4b5092d08ee9f7823a855f1e7415782bb054246e2157d187055e45523ced20b22da0a948d042ad8f3a0ab415782c51de10ab68dc82ad1e611e769058f0d056246823c3cb3702e51d6609f93968d431d2c0c842ab8d361a841558a288d8326444054685800e05e21a7c8d5069d139e2428c58878b063c1e241d982a20764273886a8aab109c32b43c582a20f1440886c9087a139e342889489cb062c2228ca885931394273878d0f261fd411782c88a871d64434855489cb2f0c27385430ff21ec4164426b8af6008a126c24d0f1a1e4c3c382c10fee1392126c6c116322f0c13587fb0f620932155c2ab10991e0ea8193530429155624e8d5289f73cf4a24875883ef565c99c416d81e607da0b0c16102da008a0d9c5f509f504be0d980ab025e15543c18c930cba40023c1c78303320d123c1c6b90aaa1b3c36f866b0bd51c563ce8ae301de2afa2aac55503322c6a2aac5550d66056c33885ea8aab0664210801d068a36c464980e7030a164c80087a5101a2c9459086c91612564c94b4345959208fc55d4329956208fc55e417184ce008a097c0ab036604bc0b884d10b1a2c2a0b8cac1277e2c0c0778b0b0d7212bc93090dd03ca558cac7852502e217ac2b585691bb6548c1a28714825f02ac1948b0116162b5c064839b0da64e3c26885550822252c427867101c22acc574817d2abe04bc5824329836602ac1948b0b277e12cc2928ade86532c2c9df92d109662beca2695a106a60eac368958f2ac6100cace895d0652548c5a2885b0f05253e1c88ad6929b213c42695690e96365c40f864f2b49252e2568294919f07ac6c94479882e31ea0d9c1b30155032e3588789019611e46e64415876a0fea0d9c415033206ca355c6ab0f8a32ba355d1010fae44ea0d9c415119e252c5808adf15ae06cc55984110d55252e5808ad70f12252c55986b11b9a032c45389271c362c0a4a5c4b30a49233e4678b00908712c4292434faaae0d3a3cac4b10f2a1c6c421491f88de247c236491d95662c140ab8ae891c313bc2249400919f233c20a460d8d621832467c4b10a4a1adc56f824f0d5521ee1cb8ade8d57233c560432995be11b402686ab15ee0ca456746ab872a2b3a20acb2b16162c6c2108abb018e105407087a1123a3dc220acb1b08422aec0639001098a128c8408ae7072e1aac5648db11926039c0c293cb09b630341d2842710f62b5457e88e111ee1052210d0010da2164c0fe86b90b7210840ad89b92b211aae0768397018e1aac606494983fa12bc0b4471595be0e5c57b8acf075a11b438a4943831a21aa21ec43d10d7250c6ec46858d0a21aa2b6c1fd02d20eec2b64947897620443374945914224e494b494382a2382249fc76b1a3d24f6676851119d124de0c7818d178d24be4aa88211e8d231622894a88e6711c46b6432b86562652134c25d0952295418284cb076a07fc462826904ce07ac0d78e210e6635822e5c74b0b951e8e184891e8adb15b407c83148923124424383f682ff1e8c0bf492b82fa3d3a491c28505f1247e263939a888f13bc223940086b3114446e4229831611141144357819228521aac35506b23fec1ab8fee8efb1df42be491d8f122b72484c789176523f6225905c8efb1df424b4355a3ca46d41aa901c872709041c9488b806e543a02fc05f11151ed63e987b489c7127427148f9895229921f2c4bf07c9) (ReplayFast.packedGroup 6 0xbc092831500be03dc0d7946e80bf00bc295856d04f235dc1cf8285053a0d4c1ff805f03d60bc4172834b1c261c8c118811d1eda01f487d90ed29ea1cd493e827c823b156408e4231a1be43f48978f6f0462446a0f5c05f08b60a146bb839f04f2129418a84b904c207aa12fc3410ae1049612f80970971017e14282791aee0e7c02f88770041017e142839f1aee0bd41308020805f0e7c13c8d770b7e09e46bb839f094a17ac2518285005e0d0c17a845b1a623f8403d402f84f235dc1cf8285069609842ed839f04f217ac0178303098e1104943809c805f17ac18a8d770ada09e41cf84a5095e1264242830f04be0d2c1428e130e320bdc049812f005210e401e80790e461c1439087730f8600941b9829d06a60ffc1b1847b00be157c2a08e35005e154c9bb88b912be049413d8dc700ba42d2092cf83024a46422a9c7db22b500be64887df121e257c017855322ae20b48a9402f805e453ca0c909c805f41c491f802f22ed15064968e3526ee22e4460895f12261504296853909fe16147ce45418a82485c85a9419234515062999291234d017e03e93771172257c02f85df252215048d245dfa17e48cca0c91ac8a834a4429791b080bf017c2a08c9080bf42dc8d2805f24290d8e17b803d053a4fc400883630bbe1d5403e88932269177e2ef87772205177e3ec91251ede446caef90de897312e41a545bf8e8621dc3b2456d84f235dc1cf856d10ee09fc1a582e7050a00822b6c2791aee0e7c25284af0946121418a82850ada16fc2ef8a790bda178c17b809706264efa2f1c56d062a35dc13c839f094a12142df85df0bda098412f8313050a07ae7f081ea8b7f14ac2f5456d84f235dc1cf84a5095e128c18a82850b7e098412f85f90a5615b41b98f7f0bc61bf22fcc4850bbe4d3c53c85f9062703dc18945f9850a19ac0f5c7af03d64e2446d87f88bc70b9401045df99c2569c04c81728adb16fc13082791aee0e7c25284af050a15b409785db88b600822b6c52b0ad916fe13c8d77073e129425784a3050a0bd422d93bf28de4fc432b456d8486157e2af8b7b0bbe2e122afc5e30bb62df21b1cf4f20760494821411d86c604947b78f691ec63dac08e8f6086c743e487390f721aa047487e43418ce2555a145c1af255109e613c84c7095e0c0c0fe9335073e35dc18a822f0ada4ed413080a10e320a2a03dc6d100f61b7a13cc28504f20d041cf83150bf20bcc22d84a9094634c4135836328de1b9213cc39f1aee0c541428303015e1c1c63b93bb28d209e412f84b99c261c6417b44a5860630dc95a43b39a62090411f8b0b16f20c7e35c928d02bd05b6366816c84ff1c64709426b899e16f20d0c77b0ed9047e7fa810f1de9022e13584a480573b1486b829d21d20bcc17c808b220e0684015855f1f8900ae86b8ec5005609fc885402b81ce0e340158df31bde14d48c18c0b285e246408f84b911763d9c0578837221e1c449bb825905fe0c7c1d987b90d25068676290d721d20bcc17c808b220e0a742af8fc5034209fc1ba910b0b7e44422afc113020e442ca9a8f6684ff157c99186c483433b144d6810103423d9c08f910b0abe2adc36241a193ee4f6a045c73f00ae00ac14e85310daa3f140d08dc9121e24544af937f10e609fc9488c5d01160d4c1ff863b0386017c59194a72115068614e86d51f8a06849bf873f1bbe15fc2ed910b0ad217aa0d0c5310e2e015c015886d1172243c04585c504b21f7c064830f02aa3d9c0d0903c8dab14c438b805700561cb43ef93810afe1b5443688b90116041c2e2825903863d9c187815515f640f402189168dab1cfc02b86d48e5b1cfc02b890f0dab257c9bf827f01e2377a0d0c0430a6237cc6f793d7059a15fc8458dc90342017c48746c5a1ae443c38882452a6a3d9c46b825711721b14889871d0eca38f43a2911100221dc43f087368d8b54d47b38257117a259c3888b1d250215fc3a1878b2221185e2ba8875161117c635c8de48b8f01bc9d245ad90fa2f1223dc4cf0daa206c23d44a59e063ffc087881682bf016c086866d02bd100621f8cc482bf057c69840df8166037a1dec5a52ab50a1e62287f3182d09ce0968fa684d7049c08a8e928307016c08681678cda02aa02dc05b2b0202aa02dc0ab0842016c666815f830602aa07dc6d30b59016e055842104d602ac35c80fb0c7607f40c186d1099e16f404d86df00b619dcafb8e5324861ec42f582550eca49b40b385990af61654139934902be07b40f78023050e30b42248787280909ae055867301f602ac1de88050d7218ec0fe86d11b26026c36f8677102a17ac117926d02ce10043b68217094a4d242bb815f03de12144cd828f04d61aa2252c5a70e5910060b386d10d7207f45e5845b08021aa42cc857b0aee129401143bd898e07f4259951d289a5684ac7952302be1c8440383bd266a0c24011929b051d016e02d85c6894b1214147440197960a1422d87fd0c0903ee0558421015656040c180fb19990cd6a44823709063ed2125d26d0bd50686151824a81f70cd4055863b28de0684268938f0d721b4c0fe93a31c8e536405b86a9133603ec3024335866a17c493684a5098a10022f8c335078217c46988bdb194603b493688c3075619cc395880528f517c638783358be2129419e8335194a10845fa8cb91aaa341c1f1c0ed0f05))) (q (ReplayFast.packedGroup 6 0x112c11881d8829713c4055814106c6052c2618ae482971e5458b407b829602ac0a083631926130c0ff807b09e21e1c3bb8b171a7a1bd41058c71017a189cae68ca7186a1a6c3b6844d072a443405290fd2bca2f24333414b815605041b184f10f0e20140a5817d0a8505060558199028106560a8838e82830d6403d80ab0f0e1ddc0ca849d1b2205442258d3d041202f40d78c710946050465384c107420c0c73189bf068e094477783b107a223cc44e86650f6905061ac807b0f0e1ddc0ca8d911a7a112c0a889f5015612f40a086651a7d06560ca8cd686b313c44cb4195815606640ca89f500f613c43c38777162e34f453481530dea11d42388c7106b21dc411486cd1a710d661ac8ca7185e0e3440e8d38832b0f7c05590010b261d2c0cc877113ea13c44ff8665292e4c6c00e81bb032a1ea684a882d2121135e0cc80aa80f702ac0cc807a85a30e5c168407b80f61f1c45088ad17c234e4366936105561dc47f08d3e80f71ea445080ab1926400426b865d09e217ac03d44d78b261e94800880d1b62039c64981850d6a056c32e85d5003a373c66784a107be135a3e3c4f1162d1ee61d2825d187d1ea63d488a5113202ac0cc87b5815613c43c38777162e34fc47e8185031a324c5f047a981561e1c3bb88a511de13c47f0877102b21ea4271866516211ea605587870eee05643f88dc30cca34f23d1c6650155150e4e8904888fb031c23e44f182ce02ac2a1925902e6116426f957d09e20f0433990010b2620144e88819222620cc89e876d0eca0e8c993454389e202ac3b8867303321e1c3bb801d0a8634f2278cd3b09e255f466b44f199a613c45e0817301561dc43b5867319a113c605584c309e255d466b47878f3634443c38d128f3710840554795986a1db434d80a501063b323c5c7d10f9243f23c3c405089d0ee6181898307721e3a14fc3ad053e0eba3c1c783104220b483f4783a0fa209c841460d8c9e19f2168c5e50c19052e0a58fb105a117260648b6083ab17240ea81cd0fc51dde5c08b8303322db207cc0f906d229544c84773aa962e523b8cce919f2066467d44d789861b4c0ff86b509ae25321b1c6d303fe1adc64984f11b5e1b7c2ed859706c51d66332850684b701c412d8281182a5522199c3b5097e0cca3aac4a111891d0635c934924c2391403182388e6f51bc035938e817302e424b47359caa138a396c0b70e751c8e0a880c520763b747b2472185e21db2388c2fd2a320bca37ed30926151b5e36b81cb038e410236bd08f03a240c236ac7f317251b160e58ea88d7f1cec0be46bd9042412234dc75b2af11a4e8f587b923d919ee6028c388cd33d8c0838ec0871303241c480c516dd17e646588f916b917b61cb8c9c8bc7391467b402b805644222efd07503a23c922edc6dd0ca10ac614e867a8193031c06481a2854b0a0448d885085470a947478ff105463f8a152c2b11d0a0a9474142b1857a0ac22e1c84b009916fe03e8b5911a63bb22d8c559290515b60e290b2882b12a420a45678a2a30b22afc6310eb1154e24194f28a831adc3ca449b89361bf448885c289c3424c76781c7208d12e6aa2841a89371bf424d853b0a5a3c7a24dcf150a6a485a246c6632586254a0b6cd09192e342c0b68bce81e703cc92e881080eb5444283927f00e9112634c94c8885f161c2c18f96871f112c0a043638da6138424d85ea860f1b442468303060e1d042de41d983b21a0c435434b8d6e3f2a1a1c4ab0aee17c49c782cd28dd0cb6a4e8984858f428c2c942af8c56201a0d1cb4b16a206645a9405f8b260dac1ba8371080e13042de83a10cda0b1c33b876d00be11641a581f11ca609b44f1405f8da21ad433988050cee1db436f8421098216f426d84850912068ca2c8e530dde09b440782af0f92017c2d6823f16a5068e3b68815034610b430281e70d520cb42cc8597085e05cc04387c91cf6042474742c78cda164c1b5837506e2108426085bd07421e8407086770bd61db40ad869b0696136c2428363085a079c36b8343058e11244f443638f42394c13687ef0f9e0aba1a5c4d508b2125c3f69458864f127c454832686870ab41b7842f1d9e443c162913881f307fc1b495f501f10d062d88a2b28090bd6055819906c60e8c5dd83a506860bd4261896f0b26389c3fd86e906810bd61498b5b05ea130c6498cab0f4203841a5878904862b9c0f1867315ca3d5c65a815719190d8e1d1819906860e941c6859308421e9417a8b5b047e32c43d485e10d9a1af21a5c2f50d7e32aa1a1c3a50746066462843418d6a1b4426281ff1b624e8c4d6815b0fee16da17acb5b018a31420eac5c903aa1e6c75741d583aa40bc81542e792122f9210cd3731b7e35940e38dd2829b56bc6ba4001829a086424a848900021e04af64293852602aa091cecf1cfa048c794420f818e1ac42f2820e854f0e5c43342a1a3f2469c15391d084ff1ed43e087c70fb2495213ed15305523b7a13cc567008253b2118c80d200107ae149831e824b03b425e812526e20e3a0d7c49f0cd1049611f8bde823b2de40638d1c80bf46ec8c482a1241900be04d8d3080430a141cf802f00be0474010856b05ed00861cf8d7700be0a1413c84a504c2008409287f9102a08ba092c4271b2617b208ecd77050a0e7c13c887704fe0d2c173802080bf0a146bb839f04f2) (q (ReplayFast.packedGroup 6 0x1464055852b1c8213f407d8f8101ee242c0968121022a0e341cd839d184e2d0c5fc86c9060600cc254826701ae0d2461287810d62386c2ba89291266173433b83588a5714641ce8b43181e151472084fd0156048427d86730a151466341839d1741142e1ce8c28858b16642be42798e364b1a051d4230a3100b613c802d00af19dc055402d858a09e42ec856b1dae15448ae80570aba456c05191610a1600b43858d43025e21bc2bf852a8a17435408d810f03a2072c7bc87b91fb10b162b782790bb215ac76b80a322c20b148ac945d053a142c3df463d820203fc0358c928bb301f405187d522c109e6051916104f2176403e85330a7e18f22ecc72322b6176413c80a322c216947bc90d502363b5c0f894908e4709e405191610a7a14bc31eced722ba07c439145d984f2176476b81f10146458431e915b0a5e4574391ca9d298d18f613c85d91dae07c48ac80a322c250ec41891628bb3028c8b085370a7a14fc8ae915b00fa2c748b180a322c2208c3e64279814645842ec8ed70a6e457413c85d90146458476b853f00fa14f48ad863d0b4a1f4a31ec0a322c2176476b853d22b604bc92d87c08bb3028c8b085d922b650ec41691628bb3028c8b0852f22ba2a742b7d1650146209c8b042799a664262051c63d22ba1f2c76b856f0156028c03e852d22b609e402086730cca31ec2ec40a381561f2c76b856f0dba028ca07915909be1eb45858723105245923d6c7cb1dae503c8ac90d50ade07340e9909913c2413a051c7cb1dae02ac339827922b607b482781e7213204ec0f89159038615bc31e915d0eda0a7416e914b01461eb4463916526421d14445928122c51f2e3e5807d0c7a45742b4853122b654d43e9cf7902364352295d2e10a551f2e09490d48f83071c827463d8aae26ac76b87c100fa14ec31e94bf22b51f1e00394ec8f8326ac76b950d0f7f1efc7ec463d853a50c484c855713561f2c16d914b0f8e45940b788c92822102c76b853b0f82456c7ec888906ce18f482747cd8cc645923e5d2f905e51f1e2ab86628f830bc40898ed68f7f043c86a47b9a09e0b3484c47b5a2721f3c8974795889a1db42b180891e151e1e79a924b0a6a48fa0cac23d032916162c285891e51160e2c18e748efb2174577888f11e91dde0ff86d98db21d6a293c52702e51dc65ea8bed03322fba0b6c4c702d91be637c8e2c8d431f94350475f89460cf23add46f01ca195c9c7839912ed1cce3c9872910751c8e4d992c68e131f5c3e88fa88deb4004055469b966a031c5e845cb8b96213a288c0e10a211a4e1ac8fc88d1b1ccc714468b847e2f52342c5330a5e4892341c23f073a2d0a32fc31f015515161ce8397180d14ae29593808a3314ac28c407b8a8a01ea2a3c54700f514f629e807a810f021c03d4081810201ea03fc07f00f517762ee807a8bcf179c03d453b8a7601ea29cc53900f514de29b807a8a6b14d403d45338a6601ea298c53100f514be297807a8a5b14b403d45138a2601ea29fc53f00f5158e3af807a86f74c241bd433388a20cca079c6cd01e5139611e84e4868f0d1c48e45498ac61522325c45d0f71170eac185c2888f070c223431386263e022afc1c31491078e0f1855e82c3004c0b043998cbe0e6213cc71d04f10d2e1a580aa81a3123c0684649929602aa323c0130d09189e082880a8ba713f40cc801c8b9f174c34685ce8bf308f40a8818b0bf21a0c64345f9889621aa2f9d40f1f8a4a044178fd28ba31744766912f02263f322e8c5d12032043c79345d182524e622e4c4fd2af600722b8cbd1047e2dba2a4c12f0ce6457a2a1c77d0d510216042807a8a231e841ab82e71ee109fe13f87c10d261f043df87cb23e113d642d85c889e3074c0e6903283730194ad593630371126e3ad807a8887565c985443d8eda05ca202c40521fe44c43ec9138880b10143e587cd21f5101687e87d3225d0f462fe8638878b1adc05543b185d21db21cacb2f00f50e3e03d852f21490dee31a94b707090d66288807a868f070c2fc431da0d2444c0e88f0e86332014276828720d1094672c82511efa0c6c7cf425186320c748bc42318da652f2104c209089a110c57b42098e122b3a044c08900f505ce2b8849b00f505c627a807a8297192c345864880f701ec0a58d1282db4c140b84159928a29a20a5c07b1a221b4435b8549029634240ac81731b061b7ca3780e50cae039c39885d5030a1e94406865d1a161aa468785750d9217cc2e895930c8d05663c3877700f6052c68486b11a2205649b38cc10ce6199457f8d0f089610f44a1886b0ee22f3c0c281e51ac2317c0738f7a82b301ec686816d02b233020b6c07b029634444a584cf099613443b88bcf0ed6343c3368aff031605b20acc07b0f0e1ddc0ac81b30ee23f84687414b80f634440a586651a1e19cc57f93671982342c0cf8c5f0f0e1ddc53c839b078a1c8c3b882c90755052e03d8d0b1a22067c62f86b70da21e1c3bb8d0d0d5e1b7c20285d5018a252c2de884f198220343d28f3d1142229c440814b02e629e46bc8ca10352039c0c28dcf1a1d052e1cd87870eee031403d8d1112f20dec073935f179d050630f869680f71e1c3bb84f100f6050403d87870eee090c03d817306c61f1a0a0c243162901ee055807b0cca02ac0a08363003a324c0c284f10f0e1ddc58b814b19ae) (ReplayFast.packedGroup 6 0x36b403783110b360bda0d0c4fd06ce05b61138f1c82c3005c00080ab0ce60c7c014866d01fa0484093838d02c21f443e287d71e8639fcada8e7a82c3005c18f85eb024e13f42d381eb1c3a0d64085c7d11e4103f6058812d024204540938e6d1d1a0ef474581710ae2169c07ac7d11d2103ae05982c481bb44bc29e9118814f099c05340d79e4614b4796403382562162014c00500020e340198461005203ac461825d1bc60c2c3884029815619b401480d7000a00cc23085bd04d6254c24588c30e864a046eb40d79ca64b1a014c00500661184055831f0cda19cc0008017071a378c01488c2806702ac33684fd063e19cc0028001002e0e3406e80eb01ae00cc014c02908821b1c07a9053051100a613580751ca6198c07e83bd005253b207ec2671996017207ac4410d8e20f4727852680670e340008005015619cc18f866d09fa03740758033015619cc18f866d09fa037436884cf0b0103ae22d82852b4e06843a2874306fd035e055866d09fa0c7c33980d701bb0e5c2f68c89036603d206bc0ab0cda001406b8d9d0065035e055831f0cda19cc0028001002e0e34506878b0da236742679583013e09ac03a858d0f5e1b742f58e530e5609542cb914081773f2429b8fcc814f3b1c766852f1d91001606b8004813f1b4422086c70dbe1ad43724005814e027c002834b1859029e00080870eda158c766409f81560c7c3368673000a000404f80a7010e3b42053cc0f013e13f461488031685027e1ce8c0f0fe6142a002c005015501d613586370135001600281a68053105c3f440058ce6001440284b10a4a1512002c545095219b4339816d099e0a5407e4001800200a40d3854509520e3400240298002035c05586730002005c01488050e5601d49558fd280eb046408591351eea0ef4636876d00bb447c895852f227900a600085450156000442181a6800b133c04f40018156024c04681f103ce07b41c686730cda0c7c27e800100521b7436d80750176058444880eb000a042c7e48a9d0182117a002c29d0352528406082e921d6410484791091ed6436c02e813b01ba029c00241a9835258ac7b341a981ba31dc0598573002206a420d86a8835320a488440eb871a224429781a9021603ac7b7909101ba31dc32080b30ae60042075c10b053a528417480eb1eb6421c84280e1061e348a075c5130c82004447280eb221e43a472490d681d7042c11980eb208e392481c40eb827603aa119c7d121c103ae0028c09014e03ac45c946912be371c7b141a98a5e0a747dd8fb31f8a3f34a5082e91f823efc9c9927d1811058605d8001005201d436d86dd0cda13f433981f103ce005c69b81610a5e06a47dd8fcd0c8217cc3a2801083530e341ac877f1a3e2f4ca2885f5086224f20b0c38d1f9237dc0858f6b0efe1664a2886a904d6026c72987eb045d02ee0468001005201d436d86dd0cda13f418f8673012607c40f381ed01761b740b0810b1f8e50ec6e58d2d10760fe43958fd282c3058453d85a51b961c220b0cf690b4e1f4488e40bb871a224451b8fc7211a042c7b480dd18ee02cc35484b913363fa203ac66d09fa0c7c33981f103da005c1138d3700e902c63458b7280eb048408a8fb7200601d47a483bd200d01d605880750d1502c65b980758c2620a44199015202e09e48094029800219b427e831f011a005c9868029022a04b4113901080530e340008bd90ce607c40f381ed0352230c03a80b10176558c1c68161046600a45a6926e82c30ec412e880504e501d6461838d17b20c7c049808d004651a40b0807507620b3cab18804859f2c4c139c8e90e5604647e94075871a08cc258879900ea0d2434b88708467201401441a9871a2f6418f866d0ce6024c0f881e703da5144267956303520e1416780fd005106a6184830301b503f62dd826a80530fe43958fd3023244d2000c66d0ce602340f881ed002e0e3408081a9000208cc07e930f276a4e24184838d0da2558c01492a504e61aa430286eb0de61bbc3b2840484e7558c35a809b0f421ec437b84048467023418f8017025a048427e930d276a3e6c113c35903d72f4c11f8b708353005c04686730cda040436e86db099e16f498792d3271215ca014c8050e5609cc9c59134802f02ac92c8017071a00a42a2935501f71344369867712ba52f441540f5872e2d52014c017071a00a46b782268053130c1c680f4802f02ac00b838d0cee07ac26680fb0da606a401441eb9b1a3e02014d4bd005106a626686d3035249642c0803380661d920d3c39d07362fe2019ce5304d5005e33b890b099a06a40d380d707ee13f41bb876d121613340d481a724b20fdc7c0838101ee1b4c11b80fb03d60e34181858d2a3e005c01983b92c3a011c2f58172802f1db427e80d7071a19cc0a7850b002e17d41438c0f168e2d0a0d3c2332102069a119c677099a06a41c692db003a1b4c1198377297a45c21bbc39d07361db45ff849b06b24492133c267223614c489242678a6e14f488b42639ed614dc7b741a79216390436982670cee4c3435a84cd046e03ec7c0925903d60484093838d0dfe146406b809303d2359c0d38263008a39dc7398359080224f20d3c4cd03fe0bcc38882fd06ee1bac4d99609034e1e7228cc38d0da6133430e426783d6038436984cd046e0e3433b81e70bd6110206bc65f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x184c0e380e2804b1d8c012812d264e198c7f58bf0825b2fc43298663130d009638f82ed005a0b6c178871d0e321c6c3b186e70dd61c1414e80ab0dba1b6c1288257025a0d4c012852b01420c0c93790811c4602bc1c18489095e17ac2de86a90afe2844327881f07fe116c189828b0b121afc33e82cb0c0e0c22096c29d0ec60bc417682db01561b7412886db264e213c24786a912a6212c119402586a6095c14e876305e20bb416d80ab0dba094436d871f005a1c7438d826b099e15bc2bf8025025a116c3368e52825b1b6c36e86e70dd61c14096932f276a0b2c41e81fd0d52193c40f867d07fe181c31183091dee474c8c8825d20b10c2601c858c825b1b6c36e85af26ca109c3804025899e0d4c38f82ed005a0b6c178871d0e361d8c37386eb0e0a0a749c7812d070a4cbc9e48495061201dc16586a90c9e207c1ff845b0cfa181c31185fd24c2008c01285890b1b13fc487891512be0db413d8259232e0f3c82a4589a77e43da2b7c7630bd5095e14e876305e20bb416d80ab0dba094438e87192bcd094638f871d0e321ba407582511dee43dc08d8f8684a3094445c895f0ade095c77f456f8a6243e408d8f8884af3b9c77c8dc706a61edc9938f0084a300b42e282510a623bfc12b8e708a833b0c75981c51d3914ae09680a080b70214363805b1df508c62bf82db05da0bc4270871f0e321d8c14e85eb00fa14ac187888d10ee171445c895f0a8215bc2c485730ad64c9c26780a10042128c25484af025a11a43838231276915ce37486e70ae5162637486e71df614c48eb857397e24c2c66e95448adf1d8c27082f105da14ac2a088770afe17ac37386b90d661c1c98585810ec615fc2f5871b0e3a0bc437382ed10ee1c1c98580d7053a1c7c270807d061e171445c895f05b61c642b59327014212a409687750e5515ae2b58f1d1dda4bdc795456b8a620f5447191ac8a571c7c2bf85eb00fa1c6438d86e70ad650742c4857f0bd605c42b7852b01c215cc18d85819df614c48eb45738d7215fc2f58c7d190219942e4802906b204bc0428f1c8adf0ff49858a1711d915ae8f18f290aa20ff4088901a8abb03ac9ad4551a46a14c4794452b9cf214c47cd45279d9614c48914519a18e44c40e58f288a27254c13593268a1745ec2988ee48a033b1c29a911689c31d8c2f344b9897214b429a8f168973486429d8f2088ef345c3578b6e88bf3b1c29c8ecc888344341758ecc886314ec88d43d58a6214ec91b4195847a0634365819502a2112c47e897308ee225c41083d48837402474785312025105e85c90c10a623aea06bc0d724723cb42989224880b131c6d6807327c9100633b86d112ae132c4ba858a87ef495c41992108773491c29d8f30876314e429e8f28873f4b0c921885087031b545b2437f9e4a14f490e40b981721aa21bbc5b105110d9e03e8bb100723c4a06bc0d7243614d478c40d78a76035a1a4c5371d950ca60d1878917110c66270831903a2071475e43198d8a40d218ac5cb1099037606e8eca8623054c0aa8b3086172e4c0a882f799c6054c5b242e9a46a2344863428985120ba488d852d22490ba629c8533222d0b3e88491070a5e44320edc08503b50b162978f068117022c40b416182c22b5a14bc0ab0cca0662144d123223214bc897427986b248ca139c5af03332c2c0a5c0ab04e602ac0a58c9304f205b40cc8adc84f302ac0a58c930ba61b241cd85e1084206642c98abb068a2b243d280c50dc5052e13c8b2702962c7a13cc5d3029609ce0cc8b2084cf06ec11684c30da6391a0a5c0ab029604bc2f49542829706142ee835904ce02ac1ac85dd0332052c0778ac884cf02ac6d880e70297164c80087a5101a173cac9814a84c3253c56f417f8da21ad40ff84d101ca195c3a58cb30d521fac3278b232946181430f93a30b6d05e618184c7120e05fa0b6c12f0d6a1b4436f85e902da1e443cb88cf0352164c8408178835304bc0cf8b0a82db04bc0cf816d21022c2a0b6c16d025e067c585859302f355a418386d10d6a131480084a328b24f2c26d83a50e961974a38885708d61e3c0d4416d8da204bc35a86df1fc2212c6c9867d102a05b471e85a5134a14045dc8861045e57c438a87c91b6d05b66c98815103204bc368884b1fc24b0c2e984cb24da067c35a8179045e233c3b281010e2a15e42db816d09464f2c0cd84db06720294002842505460ca20b6c715020205b43498b2082f3364c40a8819025e1b444258fe12586174c1ff926d033e1c149938353210205b40028297062a0a14130938916420e7c5088c7b02f20d64053928120823b2489590eb21b609761e78946800b029400242338c9e394a0d4c101129a198c6cb80771b1d06862e386611ac105b6097926d277d05860628ab2825b120c99640fd87362b5a04fc17d0631005e00b80aa80b704540968e8c802f0e742a281a7108630b2002c76d014d000602b80ab00020e3426f866d005200140008673002e0e3422c81f108c6164c80093c90da2027c3a58e532bee122436e895b04aa26e43f484171c3a53b4053402980b60432002c001071a19d40968121024e00143b6849b1cf63c9c3e88d5d1e610016000838d1add000600b838d0002001405586730cda0c7c27e8029024e04b407e816103423ca43dd8f2b0b8e05b20d0c441015e0c7c57081a102e6) (q (ReplayFast.packedGroup 6 0x1c6438e84df05ba1c7c38d805a80671d8c38d807f0dce0ff40158025006600d601a806d9de620bc77440358a6246bc417919a80671d8c2f787190e3a17ac35a8033159a01b4072803480ff1d8c01580250e3a1c6438d807f015f466441791aa80ff17bca0e85eb0d6a00cc56682d700da03fc26f802e806702dc05785b680571d8c2f787190e3600cc13a85eb0d6a009438f871d1bf200dc015807f0ed2016c085882f2205016e2f785eb0d6a507403180351ca203ec30083f900b5042e2898037004a1c7c38d938f021619b47f0837d277e4c1c58681fd070a2532085c0250ec6394c425932728a2038e0f380d9820a4c7203fc02b0ec617bc28985eb0d6a37e43318275006e1c6438d941d0afe009438f871d0dce1c1414e877b01c6172472983ff10964c9c1a98375080e036403f810b105e3c8a085c71b0e3e1c743b18705053a0d646e381eb118e0c7c970867d0c0e20bc78c80b31dc901fe03f810f00aa09ec46388bb021614c480695271fb9042e7ef810b2029036606c81270a62436c085912a824f436488f810b8796251a07ac0851615038e2f785eb1bf2198c13a866d1fc216bc32e837d161a213caf8807703ea4efc585808501b320bc768402b8ec617bc28985eb0d6a37e43318275006e1c6438d941d0066009438f86e901b203d4332866d0b5e193c08582ef00564efc0fe926d0d520eac075809b06ea038c74481091ce5042e87a8e2b23961cac9df855d0d5103d63b185ef04ea00cc01b85130bd61ad46fc80d90cc61c6438d941d004a1c7c37385c91ca6212c993810b0ed203d48e1410ba83a1dec015837501c63c1c07ac3591a49038e08785312005036638c871b283a009438e8763220e47ec8e082ef1e0a0214585866d0ce6394c1d98401272216b2059c03909fd00de012859329324c9a019c275004a0e3401984df0ec617bc38c871b283a009438f838d05e617ac000803700c631ec23c8e51119a016e2f18741047500de012871f071a0bcc3b186e70be64e3c01b926d073603f41208bac806f0e3438c8397073600dc2958bad047e068a01bcbb5047e2d5201ad3b5261e16da019c7d1022a1b9c3b18275004a1c7c1c682f3011e1c7438c839b223a449c69190e0804b1c641788025006600dc08881151d9d00ce01980352a1a0094178871900b6028609380f480b700cc01a950d004a1c643e88fce806b00d401282f10e3a1c6402d87d11e2d016e38c871d004a00d401b8127223900d601a80378fa2009201ac7190ec600d42988025024e449a01ac2f1006a009438c810a806b00d402d802505e20b6c38c87d11de100d648788b9006e00cc01282f10e3e1c643b186e90e0a0a7401a80a10072392c12c94eb09fe0f0473e860703de186c0be8d4d008603ac33e86810d72008c36d835e81430bc43e88ee080b70a74012806112be371ca258353004a0bc438c93270fa23ce201bc02505b60bc438f87190e361d8c14e80a1006e016c2858f231de63cec673939f1172257c6e3944b06a64c9c79f40a19d463a6c74c8ea900c200e467388b912be371ca258353264e3aaa02dc05b0c2600cc01282f10e3e1c643b18edb1e420f3c18d896507d5016e3098037004a0b6c178871f0e0a0a7401a84ff121e24544af836d143a3b540308dc728960d4c9938ee2806b1d8c4b28033804a0b6c17884e10e3e1c7438c8763053a01f41b380330466339c45c895f01b20a743b1871d09c20bc416d80250e3e01f402d80330e36035c1b387190466339c45c895f006a14c4837861304a202aa01acf13234a48544718dc70166488a019c05b0e3e138403e802505b60bc438e87190e361d8c382829d286200cc9108f13234a489483590b7063604ec1e481c7006a489c00086070cb219f2019c50f00b61c7c270807d0e321c6c3b186e7053a0284019925105d2038c83b403389c2028402d871f05e21c741b3807d004a1c6c3b1829d19ce230448986e70e0a00040428111025e15fc27f83fd1f72184c01940a180b61c7c27082f100fa009438c871b1e523cb4752831b079e184c1f582310155016e0f7805b014204b2128c71f09c201f414e802505e21c741b387630e3208cc67388c112261c1411884fe825b1c7c270807d053a0094178871d06ce1d8c38c823319ce22e44af812d025d08ce2a89220825b009416d82f109c21c743b1829d01b21d8c04240a180b61c7c27082f10e3a0d9c03e802505b61c643b1829d014215fc382860704a208cc12b88c711c604b499383531b8e48d490a8c2b19cd095e97088bb09fe339c91042518e0a3c4c22a80d881430b6c02d82f10e321c7438f84e106ce01f40128763053a02840428f29113e0362119d1a50a6246b2096c3d5244503667898f1d1dda15ac6e380b386a64c9a050c71d0e3216cc0f787630d022bbc0598043004a1c6409680d902fa11741f380a110f504b612880da80b707bc01282f109c21c7438c87632862016c34c862d025a2bbc340405b83de1384178871d004a0bb438c87630dce08cc2d983fd17e24c2c00980ab0cca016c520865504a3108407e423383de50c4097823309c20bc44a88d7284671d8c2b9412d83de04bc3e88518804b0b6c17682f109c21c7c38e87190e361d8c382829d005a00948e791e723263bec2c094312152478c8e782450cc647a43f0873d0e9e05bc3c284b481c7) (ReplayFast.packedGroup 6 0x48ec926852f244d09e60f5849b04f112d60ff8d61046e01bc70e84cd0a2e5512257cb43047e2e821aed1b920460d7492a41a5834a02c2104c6cd04110a0e31f88c7050512ae1d98bda892b099401282f8840709d410192b0891b11f44948931115a22ac346415f9c5e0e7a055c15f0155121e97180aa88cb507405540b9817202aa067c0cf015501d603a80aa88ab34dc055444f8efa02aa133c2670155112631e80aa82ff05fc05544478a9202aa0dcc1b9015510ce47a80aa88532bbc0554421aa1202aa204c5d30155100e2ed80aa88031d6405543fd8e8202aa1b1c36301550fee24680aa80bf017c05543f98c1202aa1f5c44901550c1e18380aa87cf113c05542c7858e02aa1eac5f10155097e12f80aa84d709ac05543cb8c2a02aa00fc01f01550f264a980aa870f100c05543858a4a02aa186c30d0155026e04d80aa852b0a5405543839f0202aa1bdcfb101550db664980aa86cf370c055435f9a5a02aa1adcdb101550d566c980aa8687575c0554335aac602aa194cdaf0155056e0ad80aa864715dc055431f8b7202aa0f2c1e501550c6e9a480aa862751640554309a7fa02aa179d3ff01550bc62c980aa85d34bac05542e38d9e02aa16fc6db01550b6e33980aa85a719c405542cb8cd602aa152c6b301550a7e36980aa85331b7c055428b8dba02aa13dc6b9015509d635a80aa84bb02ac0978b0b0f261e34467421b81561b4410d425786b22c0a10dc4cf024d05e64b4951082db14cc29b8f2e81a7090c19440cd82da02aa017d4810155003e05584af0d72003c93040218bca2e8a007c0210156003c06990dc801f49b40c1908108de003c01780cd08522522066c4c700ef16f4055402f815642040c1846f03fa131c25786b9086610b41dd817905be00bc1698077014a21149ff4077815601dc3388662805f42041ba802e801f02ac25786b9043603340fe8303098e060c1c38385001e1cc42198179108a1cea128c531240108ee25083fa84731f0ca47423387f2064c1ad4231aba60772115c7ff0d41085e04285e7026d00869368020842742a43ea90aa83df347c69486b7033e07bc127877083df345c2ba8d290bc212c410f81e50a4a33bc64e87ab0ac203cc0f78b048413177411541f5810a09046c041ef863e02c20d8c2030402008a074c33d09be03a427341a582e215c20b5c563050d05963b68025258d057ea2990010759035e093876d004a133c96380d71091049e2c580250ed9047e26886488217032463980c5170903fe25d8e0e81f70214120886681e7062c07940f79e0e3c2c297811081eb0c0c2e0838481d7423c848852f2119035e3a1944081ab235428640cf8d6619c4318861f0c5e28c205cc6770ce62a8205bc0b90a8502be05580b7052602bca68815e815f02dc36180d5121a15dc06780ae81ab02dc07a926d0da61b0c1498483090e08e425984ab29be08dc06b80d50812047c10985a9164606c4171859d01d611941bd817304121db43b3867101ee03f4395831c81ef471487a81291de9035e3698483046e02dca45813f01d6035c00480fa81af12ac149846f0526005c14980b701ea120c243823909561b4c11b801f0bd2537c07f86fd054a1db4085843b09dd02de0c180ab068602dc0978293002e02ac06b846501d6111c87a40eb85260a7a06bc12f016e02ac07a8293002e13242d58853075e1e8476190ff010619ea05bc0b701561ae410b86d3025e0a4c07a812708224e3c26883af0f4211bc22382a501ae03dc19180ea81ef1ae49c787370da607f407b81650eb5035e1d781a701ad04b625c8232824f1ae43698334823f1ae436980d5081216642d4813f0362268c38041119e0a47d429b91f88217470c77a8537238d03ee2bb84830da61ae4721934903fe0a64396897a81eb03d403288df27f24d2207ac6d3291208dc0318483288d03ae27c867b2391035e06b81d703a63a7206bcef503a2415a05bc0ab21ba033406984af0d7202be93084d1053102861218b6e811f1d0c045c76d004a1d9203fd22909d6491a036c06d00fe48f4296924680ff14e4297923480db48a490c85332441016e194823f05cd00de74f90650a62418a01ac0ed0b5900ce173823f04820ca40b5812e8057149c88c402589c200ac38e87190ec602ac01282d705ba4be411987d10b02473a012c29d0ec61384012802b0e321c6c38f807d0e3a1ba437386d1006e144c03f805b05de023c03688b912be00d49938e27109e040401983551186371c8eb405b8a261d8c33185130da21c6438d941d00560094270871f0e3a1d8c374829d00b622e44af8035264e389c425884f02021ce47298b0d200a19b41be407fa33a20bc8db406d853a01b491087d1239d01b601c85c5034a549c8f3831b24a1016e03e836701ae549c8fb91ff0a623c2201ac353053a371c33191ff105e48e2019c48322a100ae012871d0e321c6c3b185ef0bd61ad4015803300b601fc01a8bf100da3fb44178ff280db1ba4036810f1bd619a40759544806b00d4057407f8bde0b5c97c807f01420454045882f023d02860508ec321f214c487b40a18222022c4178ec480ff507403f80a100fe137c00080f51d0101fe7438ff70a623fe202dc71b006600ac3b482dd00b6465c7f9811521e1016e012802b00661da416e882f231e3fb408a90e8806700943b180330ed2))) (q (ReplayFast.packedGroup 6 0x52741d381fa829b0b14782414181ba14fc21840df8cc6029a023c2a503fa4b9c3a886a9008e037a08cc2d30f460b6c08c867e82773b342998ec882330b6c3d18119029618bc16980a505be048c4d2876d010a053209cc4db09461e840698002825b0214094cccb1da10466318862f05b60b4c05287a309fa02b40908119025e3dfc094846f08da05d420a80e1010a14240968ec91cde0d64085412d825e090c5bc4119815a048416f862f05b60b4c05287a3134a1db408c814c825302b409087a309fa18c431782db05a602940978f7f019e0754470831d1a66021476c8e9f1e0e0f3c322412385a617aa090c2df0c3e18bc1528da908ca20fc6e5848900120f5c3544119985a02240cc41158916124c089ce2f062902b63d182db05a619fa040cf091e0e14cc785406f8a0214b429d8ec880b30f144d9405384ea0a62018c031205a07448444031838e072c81d40038096000c018812d00a6457c13a8a7b008e01ba029c05901020b6c04282a50f46014a040c059000600c491a8129224d01bea32829880b300c402c8003025a012c430806f008e29ec0a08e2f293501f61208243167101be018812280b3000c018812d0096517c0238122809700c4001804b1e423ca42998f308097012c29f85352479012e9238537246900c600188610062015408c806f00960164097404b80fa1694025811b1f3d012e29b811b1f51005614582df24b6012c31885a50b2a1fdc35486eb002a050c0b3860480df01f414582df10c2070c0e8806f24b618c42d28595002a1aa203ed1270a6e44e202cc28b05be059c16d85050a0e1bac374800900160162037d07b0a6e41ca02ac08f02ca0f22018c03109363cc2018c0552be600c202aceff0f8a023c79c40538b92052c12b40319e1a059441480ac804f0bd426f40158096050c4bd8af28007000c27c8015004e3cc433188270159009e699853d22720a2c16f810f0236408c7d4806f096a4ed200ac4f900060ec41dc400380fa000c02992f9022a00c48dc824700aa009c14e82a90102005415691eb2a96060463787a320f63ea4a0b84811c3a4b0c921872f219a408c1ae80ad081604ec0548282804f4be48dc886103c634cc33190cd015a102c0b788c7119222eca0881130c760b8c32687a317fa526caa5907b1f52461c6e080270e0a1b9c12c930b0782186a089c8610242491c70e8113204500c60188115800613e4914407d800604549148bf12a5601f208ac5090802001c98586e70f46141203ec167022a04ba029c0031e2e3cc4018c71d17e24c5400387a329d9000e0018f1700a6196c018925b063204fa018c0530f46552c770870d0cb63af432c80ad0c9a0b8c3ab8861293639f497c80311de200540b788c7117609641e088231e7651ac221405382da18bc1038f3a8007000c042853f10c204fc09081e3044218ec3d186590cb6552c05690c700fa2ec497c80530e1a0af48d9840b02de231c46488bb282209645fe819d078241dc09c8a848443218409f812102da18bc92882078cc636620b6d30d02da505a0f1c16705b60d0c986816d8dce1f1a09fc12f05b6059c2a7412185160b7c2ca85170d52193498694170026103a001d11d024234cc85d92f90cc646a405685630f7a102c0b7922f11920dcc9619411201618ec1108002824334cc08a4119823248a478b853724310466289853d0a5e3c8208ad0bb223a072c78b403f8aca28da01dc13f023200fc0e1801102da14bc0f1920328e2477c08a901718f600ec0908fa083c707340e9852482db070c0b691fd039a074c28c416da8e2475408a900f18f600ec0908f98827f046401f81c3287604fc922816d1062480a0b6c04128e6477c008811518f6405a09fc1190082070c09f803f0a6600440b6920903c631ec810416d808207340b641e3a8e604548f4416da63a432a09fc119007e26dc09f4119807e05b408c837f0a5e14dc78d416d82da3c9429f923a823300440f1862f0c62177c29b811883c70c0409fc7c9015904664168f40807f070c920803f1e6e14c429a922d249a0a2c00881cb03a2433c83f81e30c62012c09f83bd12f500fe01f92410386029408c922d0a5a12e40088207219e01944f08e4520fe3eb40e9920f05d604848f742078022070c05281c5039a41fc9078e5105d6018c8f78115204d04660209511263a18c4867831b20fd00fe92081c3007e4934296922d0082081c86780a518f6409c00881cd241e046417591ee863707140084207807e4934296922d00824c7201fc0ad038602940088527245a14ac86789e100ca4c7483f8e45007e074c7d6831b2316483c103832105d6178c0d1452b8022070c05281c5039a41fc9078e5110120bac1728063237a47bc8c58e49204d149e00881c3014a010498e8c7b219e409c0e281cd20fe483c31882eb021204541de8f8c8a4b430c4f090748a3342f44f0906c8a1f123c24484db0abd14362228cec886f11bc21b846c8a17143c285850c8a2f0a9416f899c8a2748f42988f308a1f143c28591ea8a1f142c3e292548a1b1f5c3de91f08a171edc3e887c923d9065e1e2819689ff13fc82240f5a5f203d227fd0410a5e40fa27cc747011513ae35284ea89df0f24135956889d718843d344e1878a2102263c4c709c214e4296923e89c3486c299922a87df0c6c39683ee898f492c34292388973) (q (ReplayFast.packedGroup 6 0x211c01387af0e96059416f81f103da0b6ca41825909fe023400082cf001a0dc41b583af033e30b4407838b066e0f84089805d079a3332046c2750126023404c8e53011e207a02dd48300b5026620e8bcb1336080a028c26b004d00fe2f5802b801a059c27e82db00ae0c0c01f85b100aa015c0c1800d051200a61758278804f51bc01582a504ea009c02b828b007e02ea013c02b0052059c13a82a500ae0a2c01f8026805751bc0068029075a059c71782f30532578401586ab05b600341d6875300a2151418a402b9c5e07b416d82992bc20bcc00683ad03e213f40c1849b01321d4c0154099895e38bc2e18849109e142c159848b09060c040ae836505420a440cf81a48053059c04c802905b602c413a828b007e51bc05dc5e70306003424d81a500aa487a058c1670b6251bc0b380290132016e00684fd030600ae113800d09fa060c16d80b10bea126c0f880791c5e0a642ea807b124224e402a92011052190c36586c917a500a6a37809908aa02640f882db00aa00a41e4801100a220a41674029813200a402a82df051600340f881ed05b60234049802b1ca657dc9c282cf00020eac170805b0de228a40478807105e0172047c6f30c060954011857b0bd5016e1f9832b09520452015c0990052015416f82db0996212c01580510003000418a4051a64e4e12015c1f1011a024c04c800d07560b54af8842d07761a242f54029813216c40148055051100a616d8303007d009e015876d06ed003607a84df0052059c00681e7058e1d7c0b5400d804e016c02b8167001a015c0b286f4804f03d426f805b0052015c16d81c3027e0a2c16f80e90176022c3b6808f088e29ec44482d70de6009c2ca81f3135a461402886a88177059c01481fb05b6015c09f8301065203d41b48107100a03a41de805b0052098c244801503e634cc08080ba84c70b6c02b813f06020ca407a8369020e201407483bd00b600a40b384db067a123c00a81f315da34cc05d410789421dca05dc12904c6041c05d40e980ae03d4014816703ce010407482c6827f0b6c02b805b03860c0c09f402b805613e406e413f888e00fc09f806e80b7016c014950483f74e44163405b89ae03d40c1802900ae0b6c0b38e2f05e21bd42628d3b024e54ec26f88050692122425183a904da0a2c02d8cb3058e55a43549185133607ec0a181f280b71e8402d83f684db0a6413a85e70f42016c928416b83f60ea2084c7b7000503d6014845902ce0b1a025c05f0bd500a60b3802909ae012a02fc2df2595012e07a84c106a6015c16d816700960d3caba8805004e04249c8845909be0da4202828f06de4cec955805e82130d4c1a7802705b61304aba88052102012c07a805704da0db41bf81f1188e4aac26f805f82120e04143816b0b5a017c11f80c51edd04260849113106644f2084c05709363eac084902486ff0b6c02b816707f60dbe402837f0b4a0dbc1cf849b1f56046c79a439fa27a44ac29b812886df20141b7437f900a029c1a4837e804f118c013436f87020a1c2d68087047e04a2136c2db09820d3caba880521020b7c07a805702ce079c0f48d3309be136c1d184890dea0dbc12d8e530fea09b43fb8515050e0dfe24d8373a47e48ac2988f34869f012c181c27502b503d6260835300ae022c3b6808f0e920bd495792cc8097420402580570bce038403683211ed901b602b85ea8097130402b82db0bd6012c25183a122e21bec181834f01ea07c421e404b8f42015c2f584c105b6059c7178127073e0dbc02d804b007e01b21b7ce2f0dc10da62429614816b02d41b4844886bb1bacb124349870208fc2d642cd84f601ac16683ef12fd0d0e1fe803d13c231ec6b04321864203240628b888643032463c4235853e31ec04e8235002606e218dc5ff0bf619f2162c3c5058a210218ccf55105a3d6218ad0f721fa14bc87c430b8f0e0c2c29b85331e590c2e791853f24710af60ff875a8277161c2c1406f82760af2015c06f00550bde7b48f6b0a5e3dba175c5dd03d50b16241807681030204419882f0f0d05060a085d5066905062f285e11a8904ee09d85350a7e449206ec0dd0282117a15ed123069244ba156c013000e53b428386eb0b2a57f214bc2970dae0aa40e28ea28553430475c853d21690a5e32084170a6e14bc75b4283967e005212ccdfb1bea14bc29e8df70b62359212bc2cf09fe095c58541d183a242c207bc0f720c9095e0e480ea83a342bc29790b281ef419c2979062806f029c01b81d103a603da123c36f070508862039354840f08d411b84cd135903060528069018236b445141fb89be072e16a81ca83c7130c0dd41cb89ce066a01bc1d51a6600dc05381d71d4e3a842978ea2833b0bdc1e081550615060643c846a810302040c091ff0a7e48020c0c5370a6a481208cc0050cf901ce1da8dad00e656b200bc407075900361fd80a6800b003408c82db05a61e8c1fd8004801b046416d82d3014a1e8c152800d02961db40c093bf052e005c1bc824f075e0e520c0c2db0f46052c0b7ca811615003616d82d30f460904006816f015e2a045ed416f8abe090c04293bf1686005c268873728de158c052876d0f2a3bf4237841912f9003671782d3054a056c006879b1b720d6c2f5816f02fe101c26f416f898a0d6c71794df046e07fc37a82db0f46092421384190942) (ReplayFast.packedGroup 6 0xd7c16f859504ea02e411d84930d52193c37a40b981ae0c0c2d18329002a012414185a529160a74002835f015a0114017846b056202e41b740d78606168c194801500920a0c2d2948b053a02c4022800506be02b401781b50eaa0dba05cc247053502b614e876d00d30124181405382e601241ca403180621502022c015053a0c0c02480a4805f02e42a580b900a601a406b8045005e02e4024829d075e15641658635015901a614e800d01ba01a49fc40dd8172035c0178049059618d42df854b04ea0a6414f8667187a045c15140d78aae02e2022c0b90aae02e42ac8045005e02e40248275059618d406b86950531035e19f80ac805f00bc022c54b017100be14e80b901ea0374017829d0dce147428f8045111e014e174869f0092014a022cdbb00920c242148697008a183c2bd827104de005401183d9078e052420f81e308d900be14e80b9009203a407a80dd03221c9418484291b7a1a9c00a82cb25e252dc06b8635005e0cc4726891e805f1c941848049053a36f401740d781720a7402480f501ba03a40c8872506120b2c9788dbd01ae00be0d583e9005e20f206bc29d00921c9407480d70f6609fa074c27501d103d602482750e8e153438f819101d315e492f888f0865037605c829d0ab2152c16586350876012406b83eb089d035e19d8339061102ee14e8794817302e405d84f925f20a743b780d70876198c13583ac81af0a740588015053a006a05dc4f925f20a7400a86631a6602e4158846d099610da05cc6630de902c600a8118815b16fca2e86ed0fb209f2055c0ab057e00b415c82bb1df902ae0558ed9005a0b0c8b540ab81563c2c15b8ef481570ad49e0408f96de346424e8194811b1e6c5b2808d0022003457a86f5011e1e8c1698071178a339424d8085031a424406c8ecc812b1b2c07782ab26ae22cc3489516812702b4008408f8dea0a7c26194df06da1e6c5b2808d0022003457a8071011e126c0428ecd000a1e8c722814f12c23dbc0628c5a811f0b4c00840718ad20592008c79b001a2bd40be819d16ca20140469049001a05f457a819d16ca02340388397100a40ec047836d0d7a0044417882d207a41141768248811f01c41a9800d02fa2bd40ce8b65011a00d4621408d801a090c57a4071801a2bd4038805f04820a4c2d64071991a338c0388cbf0f360e0404686af0b5a07fc1b6835b01ce337c31485e11afa316a046c38119be338c35785e101de35f48408c5a80e3003457a80710b5a12ec3cd819d19be1b341144071801a2bd422283ff191a1304671829306da05f41c0819d207a06142358ca905ea126426e406f8f360674006817d071a1f5c3e882f1279641142cf904680db0d9c48092c500bf090c1c0405182fa0a1c2768ead20c204ac83c403f807e3474006812f00a201b403784d305da503c02f876d284230e429186f504860b2c2ab87050e3e394c0418ebf1d8e10947648ecb2b863b02037c06f1a3a1e6c006812f007e017c121807101c231e40628f6d0f9e3dc2038c2111a3901be0368d1d00a21e841d2823880db014468e82f100da0e941d0806f0f921f540558d1d001a04bc02f8243007e44c2037cd1d001a04bc02f8243007e1ed468e800d025e014403683a51872020c251805f04861bd417887811cce0cbc7098725012a3b343a5800d1eba029440782cb27d6207a036cd1d001a04bc02f82430f361e840708c79018a397a02fcd1d0f362e22028cd1d27961e8401f805118f203841cd83210205017652094ee80b7084c3ed87d7218900fe02e812f1a3a0a2c16f80510baa0bc437a8b89048600fc25193cb210254ec1d28cab2be6001461c82bd01061d74af8932f17ca0a9c84882231f99015e02b87d10fae433202bd0ad0f9242aa01fc03f00a31e6c68e403f8bd6038419087a11ee21f242b48f6e805331940658d1e8003077c000401580b601741e2801500a2015c01f8299053e34cc014806e807f016c02e801500ae014416d816700da0234038805f007d023616f83c5060236a42ca84eb08c9017e0b382db002a017403693910cae07fc1e283991ca657dc02f84650d420392038cd33014d017602e80570bd6024c00a807108560d52038c2db011a0174028801503d2015caa5808f01620bf404980710b2a0ef416f828b02ce08840e08351028e1aa2058c093002a0a041aa825a81270b6c02b808d2a96023c006801503d2014417c8566811b023c02e82df0516023400a81e900a2015c00680a7007e07fc9c8938f09a20394611894d080e0bec21d8c2c811f017416f805701ad0176181805700aa023400a81e900a2015c16d817301720172046c01500ae34ca040c48509160a5202ec8050101005600a805b80ae015200ac05702ce0fec02e805b00a2015c16d800d014e552c186808d073e04a44168dfb21be0054043904503e630b41e7846119990236393880125ca13ba02ec05b00a2015ca37803e80b7015c02882db02ce016c037816d01b9016e02b946f005101460f380008053003432f816709fa126c01485b11c3a174201fc00d0cbe059c27e849b03d617ac1fd83591e3e12ac0cf810f0236404c53a8f9c80571784ad84027873a17940638e6b17c500060138001053e385a000c0570056009c0b3803f04ea014416d81f105be016c04d8001270a394c04c81bf00ce31fc156400182ce)))) (q (q (ReplayFast.packedGroup 6 0xcc717884b06aa2064265882f08724e4401c811f076a0fe40cc844d185a002c27e819903fe2de469582430076320c5c6400b85a607fc1aa8819102a132c717808b00e6002c31780cf04a605dc4d281790b4100e69c881ff006638bc42583551032132c01b81e507ce13f401c844b02c22acc12e84fb08ca2c140db87790c5500e60199391006e132c1f381e51c5e212c1aa8815105e20cc6298b5d15d20314121839b007100ee2908760807307fc717938f066a557c7b2910321fa26e438d82ae806f06642258ccc806700340a584d708960f7c009c08d0125002600380150cfa18bc27e8045001204849df8b0b17b606343d480e30259003e97381fd2936011a004c2df0c62187c0fe89a5008d001e0038015016219f4011802d001600cc1428009277e05d4540800f009e03f2004c033001600b40118013008a005433e8007014e038c00480eb031a2f6c16485ea8067002c016802300260054003887b118600cc05380e301d606340f28bda8067001c011804511860054005824b277d002e01680450162001c26480330016459a019c2df099208dc1c6828505f6109c1aa402d8046011416f8015000e00b407e887b019a00cc70b402d8046004c00a802d006e4efc0dd893701d500dea378033808a0a2c00a867d0e6e195c0728d67037a57dc72986a107a100b6011804505be005433e81fd02ea11a4016834328de4e3c01b8991059900b6011801506fa11a4009893703760742011c04505be005433e802303fa0dec18f873b0b3217aa011c0b1008a001c1c684df08ba115c00a828b0cfa00b41b6835b0d8208b44c8806b00462c8c03a83d0805b02c40228007071a137c22e8457002a052c009828b0cfa06ec37a831301120c6c31c864729de029c03e808706b20aa2009c0450516005433e8007071a13f400e802f0b924b6c310848f009500260d480fc800f00b40228015016219f400383a50066029ca3982e10072394431980090026307c0fe8ac6807300cc02280a728e60b3c058801502960e8c16f84ff0392018c0754033808a005405883a3074a0b7c145803928e2134c22e8457006600ec380896f0bd500ee00a8045051619f40dd803b0d4618e403b80898fca0c4a01dc015008a052c04482df051619f431586a9005e0c6c14b8313007502260ff81bb043100ce00a814b008a0b7c145867d0c6600bc019873b0e0207f431380871ac60aa429b84168067005433e863306ce0114055800301120a4c18f85990065022602280150cfa18cc1b380ab0006052c3e4802f01a61b044b78087082d00e600a814b0cfa00e401b8633011220cc05440ab8b2e1e82054c1110a7a0532044c0891e1609440884089905e0dca01cc045002a052c28780b1074a0e8c16f867d05c2002424d803900c7053c98e80e30992546a01cc4f10ada03da004c2df002a394401e86330e76307c9a1831f0c8d001e00a867d008a00b400380a70012018c9c78407001705fc2f540098516005454093bf01ca4e3c127955e800f011416f80150cfa00b4a398039011208d4004800b000e00f4054814f03721324a0a884e81530b3c11b825709924d9c1be4089808a51cc01c82cf01620b5427e80150cfa038c04480eb015204bc0668b0b07564d9c164837c815300540c681c917b613fc9b386471ca1022616782df002a07f40ba8a8106fa095c273884b0e7626e41914039802a19f401c93bf1502018e0cc804f84822f6a01cc015046a002400380e5282a4e3a016c395002a02c433e8315005a137c01c8e4529de228c97393bf28de195c215814e807300b426f84fd062a005433e8395000e019411a804f277e2a040cc818d17b500b6022831505be005433e8395005a052c01c8063000e08d40b793be80c73914a77809d25ce081c9df4039829e1554071402d872a00b401c8065009f429c852852f215500e60168395009e00e4855404f805a0e5401c838f214d00e600a809d029e1554082402d862a00541ca81c5005a53bc82d905f0a5e4162016c315038a005433e802d0072416c319882d23b900e600a867d0a5e4164319882d23a500b61ca8063009e0c540e280b105ca00b412282d9002a19f4303829d20be3ff48ec919523a218cc38b8039005e063c0c49291118e4b8445d863f01661714054857f061e4b047c64087831a063c26b8bcc80a7093c08e4045802a19fa017c4fd06ce007200dc15502ae2aba00bc045002a00bc14e80ad003605cc02480b1002e014c3cd8087075202242d780cc811300bc0568045003605cc0248563053a005400b805301621e6c04383a9033e02246ba80ab02021ce420d40ab86da130c4b78402810f014c14e802f002a0114056801b002e05cc02480a7016202e42b180870156135c1a240b980a60a740178015008a02b400d801702e6012405380b10112158c05584d71b7102ae6ba804906da0d6c20183750b2e04247994053805e0114056801b073a014a00bc1730092029c058801700a6069c93685af277d005e1d7926d002e4efa00dc0ad053a0014022801504ea0c0c02485a50b2a168c16f828306be02c4a4580b901560ebc00d40ab853a379c2a98489095219442378237277e501200dc29d003602aa05cc29d000a0c0c1af801500920a0c2d1832901ae13dc05c84df03020cb205cc29d000a0c0c2d1832909ee005402482830162) (q (ReplayFast.packedGroup 6 0x2c8402784e501f1040e26b80a681ef02140ee40f3964231f404285e7018a0e6c09b40a7802a029c07982cb09f903ce05380f3009204bc02782d31a3d03ce079805b047e0814181810b02823db2079c0a700b6081403480e0814f016c11f8205043e03dc08185eb01e620f42d280151c8a349402a82c50012196405340f380b608fc10280f28207016c11f82050606038408585e71ed903de02d823f040a03dc070810b0bce17ac7b640f7840a09d40ad85a701e7126c07980551edd033e0f7804f09f9016e02d8015025e08fc102821f01ee00fc69286f505e220343d280cf19621ce41e183970d96362c07cc01d1fc23402067c30705e21bd426284a322e20e8425288910dca1c1c63b816927d6033a07bc0930f0212c402d84d7070a34541688c9a80b7067c69293cd0dea067c02d8813002e310202dc19f000a03dc37a8015043e007401c806b058e06ec189818d00920e841ae805a81ef1bd47f08815003a00e400b804f1875027e056809e81eb01240ad40f396e2031463140f188fa24c40f788ab041503b644c81da813338bc04c40eb9c5e104a074ce2f04a5039e7178126816f38bc05b40e39c5e2692026ce2f0099037671794de81b738bc6b540d79c5e0bca069ce2f0d51033e3f683be81930e5c64c40b98f46001a059c4f30a8d023e71782d30f4607fc2748055000e140c047817908c902b671786f510323f8425f827502b601240589417024e066c00384890085027e37a800d04ea07fc1b6815b0a52197413380490086086c01140738386027a030c23f00e5013e11e804e8097018402540ab847e1232054c18319f9028e13a929281430f143994001800204f204dc10d1715024e1e29168811f005447f408d84ea16da045c4cd01f1021e25d822880ff0a741a0400f9c5e187c318800e80fb054c0b1406f926625ac49d8885126a240c5b885e516f201bc03e8b55070a026c25887a5034603241cd87890262386c2c787dd0d5a14f41698b7280fb24ec47588b7126a23642ba85e50afe1eac03e81a301921e241c884712a6501f61e281e5049e2d9c59a80f3042a04bc0b384fc80df039c5b880ef166a03c41c18b54806b38bc01382a50532048c013ce2f078200340be8805033a009c5c483810bca374483c828b209209043ad8b3c804f009c1e0819d100a00340be87f30a35009e1e0819d100a00340be8d491726112c3588243004e311401a873520d2115c6814035878206746a48b93004e3114121800d02fa01bc107937b01ce0bd41ad803480df0f0403740278486020c0134077971e2d243128b6a805b10d4016407588ae072a039c39b0e2500a61f6834a800734741e28015025e112c5b781510142000c0148bd103fe195c072880d08ca45a43f88c61035e229447784e319d63f8427e81b303b2345c0c28d610e6238bc3158464805300540978b6f0bf233ac7f0808e800700540978b6f000634745e880290bf220e41c38cea8007005409780a11a3a000c41c84d10529000e1e28015025e1044232824f000500a600a812f17a20904012c465025e563c21084b1000703843d08003004a135c68b838905a6021403a402580061e8426b86070f421e040e1847707122dbc63088b50052054c0128c9880071e843c080e1038603242f280030c0e01cc0d1839b09ae0894014c0e1099e0e1404d8649107252c40be83470631000e3d0800305a6135c0148b72800703243d080e1010a000c03a84d718c901d68df87a10f4601143d181211cde16c417b4073841622944a088a7124e1ac42c886910386054c30c87f1069624aa001c085019215fc07085e50f120e6c00191bf0016126c03940039f1e000c7d294730ed23e5472f81cd03a63d7c4f08f5680e73e3473d94731f2501c6250830480d7005433e406394ee04ec73e85851e2d013e365818d02a61abc4978471007632a4412815880971cfc05140478b6a10bc03f40438b2a0a2c16f8015134a18343544039801a052a01bce2f109500ce0218b9101b500ae020860080130fec004400b80161e8c00a800b1fc220a4419802b025e0b2c02a803306fa2c2c1268487033e098416083ab23dd00ce0978fe108721bd426b879b05e213144098afd164a09cc55d87a5002e10fc56486af15aa2bd48cf84a115ce136409283a515b900ae0058fe1105e20cc2268445089600ac37a84d705e200cc1a98037264e4b94165865900aa131c9c2830a806f1bd426282f109ae3f8417182cb00aa17ac993827525ca39844a64033997e00cc610402b888a002c7f0837d19ea192408f84b7099e2f1c647839705960904042802b0a1900ce8cf8c94804b0bfc06283268017002c012800d0296135c2268445089632fc4ff8c20804b002c00a837d004a192426784b726ce047c414803315822c1c5828adf07c62bda019c44519e22f1c677824112a900960cc844519e9002e00a80250072002c01984cb06aa20cc01b81e507ce4efc1d588c3066a01c487e40258072002c0198e2f10960d5440a84cb105e20cc21c822f002a238401b8025078a02041f38d950a52002401293bf05e644f43948922807300540058033099619245ed8e2f10960d544148439033211346168039054a011c6978ca30d9603b41cb84bd05320b4c2ea81f4808f20543d7822f050a08ac1328233092900e65ed8d2f1a5617d434e93568017) (ReplayFast.packedGroup 6 0xd8c14981c30dea1974009806b01ae09d4013801d0c160f7c007401d93fe003a009c2d30055003e1b18012800f007400f800709a20b4c00780e706f202e2003c01d05a6007c268801d000e070c04280e7004a00ac24d85e71e4e2de404785ea80571344073802b1c6e02e4a1e84351c4100963d1801c803f00741698003003e001c59a801d02ea2efc225849b0f4612cc0e1838700aa11a44c481bb2165007e0018bda803b000c00e8bdb004a007c13d8776803f007c2d7806a803f0094024801e804b00740038b78803b000c00e803703f2009401d8bd10096000c256803b070a1dc43bf81010596015424d81712011012e0018025006e00ec2568385176a0e1c00e8bd10ee21ab40e184fd131206ec2fa8bd30efe040436487ab1b46367c30b403bab1e548c1e280af079616bc00f92d107aa298403592d507e2035c2b482fc806f00940038003023e2cd2012c003000e009459a801d03fa0f140e192d1289a02a46a68afb02861d342be80d2804b07fc027801d8e1e000c0038b35003a112c08f8b5c803b000c0038b35078a070c08f834702fa007407a806a803b0b2c7f0849b00aa4e72003c003006e007427e800704860814025805305a61dc402c8781004a127c5e98bd10d3603c45d640258006001c01b81c305a61dc400e84fd048600ec3f8802480b3090c23284e10fe2126401d4053800e00dc02582d301a2013e1e286d88097012419a40378486126c042805b0006126c0038243040a070c0258055033e00dc18b8f6f018a023c5d6404b878a08143cf80550006126c7b7804b0d35007616580850bce0074121804f0bd63b2a027c04f0596126c00e8007078a090c10281c30f3e014c0258f6e80a70b2c02a404f80060b2c3d18085003a090c10281c30ee2054c027849b00b5013e001879f00ba1a6c7a7404b80a60e22021c351016d00e617083d2803b0b2c121849b010a016c00e87a300aa00de0e180a5010a126c121800b006e110487e40378006002c003824307362eb463281e1093238d200ec19f000f001c165800309fa2f6c268800703fe007412180e50cae1d2c1838679199a06cc1698d2a802f090c0a982310ec1001e0018bdb0486070c24d808509a2039c0728657002e0684003802b1d99005e0018243003a2f6c0428657101a03943a5800b0936179c3d18fe1102634ac67a81531c6a03dc2388473112a225c44d807d11ee220c4928187081a2f8c105854700f600fc05e80bf018613cc3818017011a221c1a98cb2803b000c00e824317b631ac072865709a203141cd82d30bce126c04282170f46039c0d0887f01722414059401d848631ac00e803f0196349200ec275003a17540ad401d80062e34121800b17b634ac6548c6b0d5e06149ec8d7c8013010c06f4003806e000c01f827500b1000e1e28059003a08fc004800b0006062c02786cd26c222c444c81db0976018426b801d001200dc63082d30596033a001c00b003a08fc01b82050072012c03780e109ae33ac00188b507123d9c6c28081099e330c7b2845312f901be1e280598016007411f80090386087c0ad80490936021402c847900b7015476640598012021400e823f009e03bc7e28fcd0e423a02025c01d047e013c077821f0202135c46181ac8073007411f8009006e013c2f080ef0d9a067c04987810072016425e87ab072e0e4c8bf82a712e203ec40e88af11661a1c34884751106239c432896d041a0d842e787dd038e012c413866e80b3135c64c403989620e12004c015001100de00e823f009e031c05587b70fa21aea004c04f0bc200dc00e823f040a03bc366821f025e2c2c13a80cd02b602040b080fd15ae0124099820911f6126c02a818512b22b7c7e6847b001100de027800d0072007410f84d71fc22bf425d8061019a2b7201ac0e702be001a00ec0370f3600dc178804f0bc200dc00680ef0d9a1e9400e812f0482135c01a803f16ca15845848b5b1276467c4428135169100763d2804f0bc200dc00686cd09ae1bd455d880d0482016404a801d1fc22dac03b855b233e2d9202cc2410e96013c2f086cd16b6528c65984bd072e03ec34780bd014500de005804f01de087c2f0805b16f2021c5b3838703ca0d5401b881501da1e941cd806f16de005c5a1805902022d541d588fb1fea116c9df405986aa205400b8b43006e1e944068fe109fa013c11780590592028404a8ab3013217da037c04f01de1b340378b08810f016c04380151565021e02d800b009e1b341209361031622c444c81db05a60b2c5b9876b09f9016e02785e10016060c0438b0b0766026c67a95250316016a04dc04f1fc20d5401b810d101a1e9404a408789660e1c38784b3030604bc1208087009e33ac1c28561191d021e0c1812f0482013ca9284bb2b1e1fc425986cd070a026c064868f043a021a04dc8b110c622cc4328241009e178400580ef0d9a15d458480db0f7a203441a405b916222640ed82cb05a604343b58d2a809f013c02d879b014e060c581800b1a4a0f9c2658ced0316087c267877f01fe22c444c81db05960b4c49f809a80b7016c5b840ed896612c40d140a7843e09040f581831605016e3cd84d7171d013e08180a7001a013c02d8b20809f0b4c027405b8016040c02780a7001a016c11f87a301e6007443f818d01d9013e02d810318fa127c053800d1a9e))) (q (ReplayFast.packedGroup 6 0x3c1bd828b0092009c63b9567016e4204250801e8003001c002800905960d6c000801102e6171c1784011800e00141b6800b0386130c06e8009059606f40a2899105a60d8c007837b0002152c0ad8275004e097c5bb823b00210026003800506b600240358e1d002602e402281ff01c617aa009c007000a130c0734009800e0014009836c800b005c0048007001e0dec00280e104ea03d40018009000e003c1bd800501c200040428d6500321dc43d180e9098a00d200cc003001e00040428e970016001c1bd801902a62ccc22285e71d8a3b2c22e801a800b001c9e690810009006ea8a80208013001c00493cb0012001c1d283a1002e0016001800b000e135c0268bcd000600143b88007001e0dec59e8bab1776054c13b9038802f000c003800f06f6005a004c003000e003c1bd8009002f090c00d40098006001c007837b00120cd41818510801300040078017001200c40ea95f30042000c003800f06f601a426b851080430004042849b1d990026001800f0002005c10c800706f60e3423387e90202130496d85110dea01240b28008802f001c00581c30376004e32e86f48017004c000800705a600140428457002e002c7624017800e12fc26d84a7001e0dec00080ad0271004e003801309be008c0098007002e0d8c010880506da003c1bd80010386115c2118427004a01b427680512a2a1e0a012c805000e003c1bd8611033a1e0a011c013000e11fc00b40138042001c00b84bf01ba06d41b6835b06c607fc0e180130046128c1d083a5004a106405a8496804b00a44028007001e0dec0008025063a017c03f40298872113401240238026001c00b83630042008c0058805000e003c1bd8001063a0e04121903d21ae0f3c0084025900a001c007837b000213b403982871d5a075c8244023800e12fc06e81b506da0d6c0ff81c308ae135420c94c50751004e0108017036a001c1b1800f06f601ac01183a506720cec45f8309004e004a011c007001e01ac1ad836306f6414c0348027003d00860038017036a0db41ad836303fe003c0e184a108a21d541da8c2f07ca022c13486f90519005e001800b0ee2001c007837b0002005c00c802108ae008c5988b2d0eba1fcc0418ead03ee3a9a011c0030032003c00082431d2e021404182cb173a06cc5d3402180061dc400c800f0042090c81e40218006003c003837b0037135c59e40198006001c007837b0621005e1ef8006801f003c0e180170c8e05f4003801905e2006c02a943d0c62008a00dc00f0386005c169817c8033003c0e180170f4605f200bc79b000d003e003879b001e005c1698003001e00641f6802f00520f6c003845108ba005c250800103862904994836d098a1bd417883131ca6525c3f58069069a0354709803f179a063c00d828b0085006e001800706da00040318047010620b401090c88033003c00b80690386001c25093dd001e005c00d82d314824f8c00c88dd06660b1a00cc00f002e0b4c0e1834d000e12849ee8a4127c6006200dc00f002e0b4c00d83f1000e12849ee800f038629049f18025006600ac00cc4d7003100ae0078069002d0096003919f0002175c4b083a510d1006e00384a127ba003c00b81c306ce192c1698a4100664f8c0348019800600041ab82e70f423d7c73e81cf1f29005e00c80b0801f000c00384a100020b2c042800f07da02ec9ee80190eda2cb424d82431d99003e1658007094200041b3800f01764f7400b801993fe001a00bc0031755003e003836705960214000845d0eda126c79a876d010a0004003882d10423cdc32e836d1b723b32000c01b0596000c007802b0ee2006c0128091012e06c4003801906ce00bc3cd8001002e1284038845d0922122c0894001800e00943cd802b0036024400c81c3005a05f400084a1076e0fd4262803909b100b60158025000e070c22e879b02f9009600d82d3000e1bd4001800f0ee2001c00c8367004a0dec016802f006e005e2d68003000e00641b3800f00f2002c00b8b3c806f009401681c30032001c2508f85062657dc72982f10de61fb4ae8885f047649941378e4d1b2d00b6165801a804b070c1ee801b007a05ec13d80d68033006c165801b05a6001c0168089097e0094250801913e611441788f5d09b10066003802d004a128404484bf001e070c4c0810500ca064c213801904021d54192803918650096acb8024805b1bd4003402b80360a9406b4025900a554425381968037001c01281c3014a006c0078fe101b201d2012c1c3000e029400d83a3058e1bd4001800f0386001c00d879b014a0e9418b83a305de135c178849b004a00ac3d082e706ae3ea2015ccb328a60232012c1c30f46001c00d82f1014a0e8c020932729d9006e00181c3001e001c00d87a301b2009426b86f5081201541898e53005a2f342fd88f1031e03ac02b40258386003c00d87a301b20294003845701824c940e180a5000e019c16e809d0082008a00dc0070f36001c26b8003001e070c05280070036009412189ff166100960058003001e006c0e1805d167a000c00787710386029403c800702a638d407b849f112e00445d9888308ba082c05e88548037000c0e1805d001e1dc41e0844b00361fcc4029069281e126c83e401f800e0d8c40282930f4227a427a8f7100be3eba009c00706c60042007c00706da) (q (ReplayFast.packedGroup 2 0x5400280011615000e00a80050002000c560400780020054181812e800b0004002800d013e04ba002c0030002003426b8ac880030044000800905a60b2c003800509860d8c005800f06f6056c13a80270dea007472994208023001c002836d0016070c26180dd00120b2c0de8145028e08b4169836303fe) (ReplayFast.packedGroup 0 0x540018001025d000e001800700920014004808f00d500262d78002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41201 : (runProg 6 (evenMask 217) (s41201,get4 s41201 0) p41201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h72 h80 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s41201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2993 u124 124),Z7116,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4246 u62 62),Z7699,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1365,Z5321,Z1365,Z1365⟩,⟨(R u109 Z2122 109),(R Z6338 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z157,Z3395,Z7285,Z157⟩,⟨Z960,(R (R Z4548 u32 32) u62 62),Z960,Z960⟩,⟨(R u29 Z1483 29),(R Z5492 u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z6733 u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3589,(R Z7430 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1056 29),(R Z5003 u32 32),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1755,(R (R Z5685 u62 62) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z510,Z3881,Z7542,Z510⟩,⟨Z1193,(R Z5152 u48 48),Z1193,Z1193⟩,⟨Z1931,Z6034,Z1931,Z1931⟩,⟨Z2734,Z6953,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u60 Z3053 60) 64),Z7150,(R u65 Z32 65)⟩,⟨Z729,(R Z4326 u32 32),Z7743,Z729⟩,⟨Z1393,(R Z5361 u62 62),Z1393,Z1393⟩,⟨(R u108 Z2165 108),Z6414,(R u108 Z2165 108),(R u108 Z2165 108)⟩⟩,⟨⟨Z191,Z3451,Z7314,Z191⟩,⟨Z991,(R (R Z4632 u48 48) u103 103),Z991,Z991⟩,⟨(R u93 Z1527 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6754,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z367 8),Z3652,(R Z7451 u80 80),(R u8 Z367 8)⟩,⟨Z1114,(R (R Z5034 u62 62) u103 103),Z1114,Z1114⟩,⟨(R Z1812 u103 103),(R (R Z5726 u32 32) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z539,(R Z4091 u103 103),Z7583,Z539⟩,⟨Z1229,(R Z5197 u32 32),Z1229,Z1229⟩,⟨Z1961,Z6106,Z1961,Z1961⟩,⟨(R Z2784 u120 120),Z7007,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3208 u125 125) u128 128),(R Z7193 u80 80),(R u65 Z65 65)⟩,⟨(R u8 Z782 8),(R Z4401 u48 48),Z7785,(R u8 Z782 8)⟩,⟨Z1421,(R (R Z5395 u62 62) u103 103),Z1421,Z1421⟩,⟨Z2209,Z6514,Z2209,Z2209⟩⟩,⟨⟨(R u8 Z251 8),Z3495,Z7364,(R u8 Z251 8)⟩,⟨Z1007,(R Z4926 u32 32),Z1007,Z1007⟩,⟨(R u93 Z1581 93),(R Z5598 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z6780 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R Z7480 u80 80),(R u65 Z440 65)⟩,⟨Z1138,Z5075,Z1138,Z1138⟩,⟨(R Z1839 u44 44),(R (R Z5781 u48 48) u62 62),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2600,Z6881,Z2600,Z2600⟩⟩,⟨⟨Z564,Z4138,Z7633,Z564⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z1984,Z6178,Z1984,Z1984⟩,⟨(R u56 Z2847 56),(R Z7069 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,Z7235,(R u1 Z104 1)⟩,⟨Z922,(R Z4496 u48 48),Z922,Z922⟩,⟨Z1453,(R Z5455 u32 32),Z1453,Z1453⟩,⟨Z2235,Z6662,Z2235,Z2235⟩⟩,⟨⟨(R Z297 u72 72),Z3536,(R Z7406 u80 80),(R Z297 u72 72)⟩,⟨Z1027,Z4969,Z1027,Z1027⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5633 u48 48),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z488,Z3767,Z7506,Z488⟩,⟨Z1171,Z5118,Z1171,Z1171⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨Z2664,(R Z6932 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z594,(R Z4184 u62 62),Z7661,Z594⟩,⟨Z1342,(R Z5275 u62 62),Z1342,Z1342⟩,⟨(R u56 (R u8 Z2040 8) 56),Z6270,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R u49 Z2895 49),Z7087,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2997,Z7131,(R u65 Z20 65)⟩,⟨Z692,Z4258,Z7710,Z692⟩,⟨Z1377,Z5330,Z1377,Z1377⟩,⟨Z2144,Z6350,Z2144,Z2144⟩⟩,⟨⟨Z161,Z3413,(R Z7295 u80 80),Z161⟩,⟨Z969,(R Z4560 u103 103),Z969,Z969⟩,⟨(R u93 Z1487 93),(R Z5510 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z6737,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3596,(R Z7435 u80 80),(R u8 Z355 8)⟩,⟨(R u93 Z1082 93),(R (R Z5007 u32 32) u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,(R Z5708 u32 32),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6831,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z516,Z4062,Z7554,Z516⟩,⟨Z1198,(R Z5163 u62 62),Z1198,Z1198⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨(R u56 Z2750 56),Z6973,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3059 60) 64),Z7165,(R u1 Z37 1)⟩,⟨Z747,Z4334,Z7754,Z747⟩,⟨Z1402,(R Z5366 u32 32),Z1402,Z1402⟩,⟨(R u108 Z2173 108),Z6434,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3456,Z7335,(R u1 Z195 1)⟩,⟨Z995,(R Z4667 u62 62),Z995,Z995⟩,⟨(R u93 Z1531 93),(R Z5554 u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6759,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z371 8),Z3671,(R Z7457 u80 80),(R u8 Z371 8)⟩,⟨Z1121,(R Z5045 u62 62),Z1121,Z1121⟩,⟨(R Z1817 u103 103),(R (R Z5733 u32 32) u48 48),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6858,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z4099,Z7592,Z545⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5203 u48 48),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1967,Z6114,Z1967,Z1967⟩,⟨(R u56 Z2794 56),Z7022,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7199 u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4416 u62 62),Z7804,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1428 60),(R Z5406 u62 62),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2213 u44 44),Z6550,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u8 Z263 8),Z3503,Z7374,(R u8 Z263 8)⟩,⟨Z1015,(R Z4935 u62 62),Z1015,Z1015⟩,⟨(R u93 Z1591 93),(R Z5602 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),(R Z6784 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z455,Z3718,(R Z7486 u80 80),Z455⟩,⟨Z1143,(R Z5086 u62 62),Z1143,Z1143⟩,⟨Z1845,(R Z5800 u62 62),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6892,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,Z4155,Z7638,Z568⟩,⟨Z1321,Z5248,Z1321,Z1321⟩,⟨Z1996,Z6202,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7073 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z7245,(R u65 Z118 65)⟩,⟨Z927,(R Z4516 u32 32),Z927,Z927⟩,⟨(R Z1462 u124 124),(R (R Z5459 u32 32) u48 48),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2272 108),Z6682,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u8 Z302 8),Z3542,(R Z7412 u80 80),(R u8 Z302 8)⟩,⟨Z1031,(R Z4980 u32 32),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5653 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3823,Z7514,Z497⟩,⟨Z1177,(R Z5133 u48 48),Z1177,Z1177⟩,⟨(R u108 Z1861 108),Z5978,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),(R Z6936 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u108 Z601 108),Z4196,Z7665,(R u108 Z601 108)⟩,⟨Z1347,(R (R Z5287 u48 48) u103 103),Z1347,Z1347⟩,⟨Z2067,(R Z6294 u80 80),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z7093,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3009 60),Z7137,(R u65 Z24 65)⟩,⟨Z696,Z4276,Z7724,Z696⟩,⟨Z1384,Z5342,Z1384,Z1384⟩,⟨Z2155,Z6366,Z2155,Z2155⟩⟩,⟨⟨Z177,Z3424,(R Z7301 u80 80),Z177⟩,⟨Z980,(R Z4591 u103 103),Z980,Z980⟩,⟨(R u93 Z1493 93),Z5522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6743,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3633,(R Z7440 u80 80),(R u8 Z359 8)⟩,⟨Z1096,Z5014,Z1096,Z1096⟩,⟨Z1770,(R (R Z5712 u32 32) u48 48),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z524,(R Z4078 u32 32),Z7568,Z524⟩,⟨(R u56 Z1205 56),(R Z5173 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1948,Z6066,Z1948,Z1948⟩,⟨Z2770,Z6984,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3067 60),Z7179,(R u1 Z41 1)⟩,⟨Z768,(R Z4350 u48 48),Z7761,Z768⟩,⟨Z1409,Z5375,Z1409,Z1409⟩,⟨(R u108 Z2177 108),Z6462,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,Z7344,(R u65 Z226 65)⟩,⟨Z999,Z4905,Z999,Z999⟩,⟨(R u93 Z1535 93),(R (R Z5564 u62 62) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6766,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z376 8),Z3679,(R Z7463 u80 80),(R u8 Z376 8)⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨Z1822,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z551,(R Z4115 u62 62),Z7606,Z551⟩,⟨Z1254,(R Z5217 u48 48),Z1254,Z1254⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u127 Z2831 127),Z7029,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R Z3263 u125 125) 127),Z7207,(R u1 Z89 1)⟩,⟨Z883,Z4442,Z7809,Z883⟩,⟨Z1440,(R Z5429 u62 62),Z1440,Z1440⟩,⟨(R u108 Z2219 108),Z6578,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z283,Z3509,Z7390,Z283⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5610,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6790 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z471,Z3735,Z7493,Z471⟩,⟨Z1147,(R Z5097 u48 48),Z1147,Z1147⟩,⟨(R u108 Z1849 108),(R (R Z5826 u62 62) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2615 113),Z6905,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z576,(R Z4160 u103 103),Z7646,Z576⟩,⟨Z1328,(R Z5259 u32 32),Z1328,Z1328⟩,⟨Z2001,Z6222,Z2001,Z2001⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7078 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3357,Z7259,(R u65 Z128 65)⟩,⟨Z933,(R Z4527 u32 32),Z933,Z933⟩,⟨(R u29 Z1468 29),(R Z5471 u62 62),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2279 108),Z6719,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u8 Z310 8),Z3568,(R Z7420 u80 80),(R u8 Z310 8)⟩,⟨Z1035,Z4984,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5657 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z502,Z3832,Z7523,Z502⟩,⟨Z1181,(R (R Z5140 u32 32) u103 103),Z1181,Z1181⟩,⟨Z1867,Z5994,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z6941 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4211 u32 32),Z7678,(R u108 Z611 108)⟩,⟨Z1353,(R Z5298 u48 48),Z1353,Z1353⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6306 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2946,Z7101,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3043 127),Z7146,(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4306 u62 62),Z7736,(R Z720 u80 80)⟩,⟨Z1389,(R Z5352 u32 32),Z1389,Z1389⟩,⟨(R Z2159 u44 44),Z6386,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z187,Z3434,Z7308,Z187⟩,⟨Z986,(R Z4616 u62 62),Z986,Z986⟩,⟨Z1500,(R Z5533 u32 32),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6750,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3644,(R Z7445 u80 80),(R u8 Z363 8)⟩,⟨Z1107,(R Z5024 u48 48),Z1107,Z1107⟩,⟨Z1789,(R Z5719 u32 32),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6845,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z534,Z4083,Z7578,Z534⟩,⟨(R u8 Z1213 8),(R (R Z5185 u48 48) u62 62),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1954,Z6086,Z1954,Z1954⟩,⟨Z2780,Z6999,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3202,(R Z7189 u80 80),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z4370,Z7773,(R Z774 u80 80)⟩,⟨Z1413,(R Z5388 u62 62),Z1413,Z1413⟩,⟨Z2187,Z6482,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z239 65),Z3488,Z7356,(R u65 Z239 65)⟩,⟨Z1003,(R Z4916 u48 48),Z1003,Z1003⟩,⟨(R u29 Z1564 29),(R (R Z5579 u48 48) u62 62),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6770,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z406,Z3684,(R Z7474 u80 80),Z406⟩,⟨Z1133,(R Z5065 u103 103),Z1133,Z1133⟩,⟨Z1830,(R (R Z5766 u62 62) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6874,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z560,Z4130,Z7618,Z560⟩,⟨(R u93 Z1287 93),(R Z5230 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6150,Z1976,Z1976⟩,⟨(R u56 Z2843 56),Z7045,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7228,(R u1 Z100 1)⟩,⟨Z907,(R Z4462 u62 62),Z7835,Z907⟩,⟨Z1445,(R Z5438 u48 48),Z1445,Z1445⟩,⟨(R u108 Z2223 108),Z6610,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z293,Z3528,(R Z7401 u80 80),Z293⟩,⟨Z1023,Z4957,Z1023,Z1023⟩,⟨(R Z1654 u128 128),(R Z5620 u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6795,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z480,Z3741,Z7501,Z480⟩,⟨Z1158,(R Z5110 u48 48),Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z5907,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6914,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z588 u44 44),Z4167,Z7654,(R Z588 u44 44)⟩,⟨Z1335,(R (R Z5263 u32 32) u48 48),Z1335,Z1335⟩,⟨(R u56 Z2033 56),Z6246,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2859 56),Z7083,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z141,Z3382,Z7269,Z141⟩,⟨Z954,(R (R Z4535 u32 32) u48 48),Z954,Z954⟩,⟨(R u29 Z1474 29),(R Z5479 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2290 108),Z6723,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z343,Z3574,(R Z7425 u80 80),Z343⟩,⟨Z1039,Z4992,Z1039,Z1039⟩,⟨Z1730,(R Z5667 u48 48),Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6820,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z506,Z3861,Z7534,Z506⟩,⟨Z1187,(R (R Z5146 u32 32) u62 62),Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6947,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4218,Z7691,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1357,(R Z5316 u32 32),Z1357,Z1357⟩,⟨(R u45 Z2090 45),(R Z6318 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2989,Z7109,Z2989,Z2989⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2994 u124 124),Z7119,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4247 u62 62),Z7703,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1368,(R Z5322 u48 48),Z1368,Z1368⟩,⟨(R u109 Z2128 109),(R Z6341 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3397,Z7290,(R u8 Z158 8)⟩,⟨Z962,Z4555,Z962,Z962⟩,⟨(R u93 Z1484 93),(R Z5494 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6734,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3591,(R Z7431 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1070 93),(R (R Z5004 u32 32) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R Z5691 u62 62),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6826,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z511,Z4050,Z7543,Z511⟩,⟨Z1194,(R Z5155 u62 62),Z1194,Z1194⟩,⟨Z1936,Z6038,Z1936,Z1936⟩,⟨(R u56 Z2737 56),Z6961,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3054 60),Z7158,(R u65 Z34 65)⟩,⟨Z742,(R Z4327 u32 32),Z7744,Z742⟩,⟨Z1394,(R Z5363 u32 32),Z1394,Z1394⟩,⟨(R u108 Z2166 108),Z6418,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3452,Z7323,(R Z192 u72 72)⟩,⟨Z992,(R (R Z4642 u62 62) u103 103),Z992,Z992⟩,⟨(R u93 Z1528 93),(R (R Z5540 u32 32) u62 62),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6755,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z368 8),Z3653,(R Z7453 u80 80),(R u8 Z368 8)⟩,⟨Z1116,(R Z5037 u48 48),Z1116,Z1116⟩,⟨(R Z1813 u103 103),(R (R (R Z5727 u32 32) u48 48) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z541,(R Z4092 u103 103),Z7588,Z541⟩,⟨Z1232,Z5199,Z1232,Z1232⟩,⟨Z1962,Z6107,Z1962,Z1962⟩,⟨(R Z2786 u120 120),Z7010,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3209 u125 125),(R Z7194 u80 80),(R u65 Z66 65)⟩,⟨(R u8 Z788 8),(R Z4403 u48 48),Z7789,(R u8 Z788 8)⟩,⟨(R u60 Z1422 60),(R Z5398 u48 48),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2210 u44 44),Z6534,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u8 Z258 8),Z3496,Z7368,(R u8 Z258 8)⟩,⟨Z1008,Z4927,Z1008,Z1008⟩,⟨(R u93 Z1582 93),(R Z5599 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z6781 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,(R Z7481 u80 80),(R u65 Z441 65)⟩,⟨Z1139,(R Z5077 u32 32),Z1139,Z1139⟩,⟨(R Z1840 u44 44),(R (R Z5791 u48 48) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),(R Z6886 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z565,(R Z4146 u32 32),Z7634,Z565⟩,⟨Z1309,(R Z5242 u48 48),Z1309,Z1309⟩,⟨Z1987,Z6186,Z1987,Z1987⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7070 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3333,Z7238,(R u65 Z115 65)⟩,⟨Z923,(R Z4507 u62 62),Z923,Z923⟩,⟨Z1456,(R (R Z5456 u32 32) u103 103),Z1456,Z1456⟩,⟨Z2241,Z6674,Z2241,Z2241⟩⟩,⟨⟨Z298,Z3538,(R Z7408 u80 80),Z298⟩,⟨Z1028,(R Z4971 u103 103),Z1028,Z1028⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5636 u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z6802,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z491,Z3774,Z7509,Z491⟩,⟨Z1172,(R Z5122 u48 48),Z1172,Z1172⟩,⟨(R u108 Z1858 108),Z5966,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2670,(R Z6933 u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u108 Z595 108),Z4190,Z7662,(R u108 Z595 108)⟩,⟨Z1343,(R Z5280 u48 48),Z1343,Z1343⟩,⟨(R u8 Z2043 8),Z6274,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2916,Z7089,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2998 u124 124),Z7132,(R u65 Z21 65)⟩,⟨Z693,(R Z4270 u32 32),Z7718,Z693⟩,⟨Z1380,(R Z5332 u103 103),Z1380,Z1380⟩,⟨Z2145,Z6354,Z2145,Z2145⟩⟩,⟨⟨Z165,Z3417,(R Z7296 u80 80),Z165⟩,⟨Z970,Z4563,Z970,Z970⟩,⟨(R u93 Z1489 93),(R Z5516 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6738,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3613,(R Z7436 u80 80),(R u8 Z356 8)⟩,⟨(R u93 Z1083 93),(R (R Z5010 u32 32) u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,(R (R Z5709 u32 32) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z518,Z4070,Z7555,Z518⟩,⟨Z1200,(R Z5166 u103 103),Z1200,Z1200⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨(R Z2759 u62 62),Z6974,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3061 60),(R Z7173 u80 80),(R u1 Z38 1)⟩,⟨Z748,Z4336,Z7756,Z748⟩,⟨Z1406,(R (R Z5368 u32 32) u48 48),Z1406,Z1406⟩,⟨(R u108 Z2174 108),Z6450,(R u108 Z2174 108),(R u108 Z2174 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3458,Z7337,(R u1 Z207 1)⟩,⟨Z996,(R Z4687 u62 62),Z996,Z996⟩,⟨(R u93 Z1532 93),(R Z5557 u62 62),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6760,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z372 8),Z3672,(R Z7458 u80 80),(R u8 Z372 8)⟩,⟨Z1122,(R (R Z5049 u48 48) u62 62),Z1122,Z1122⟩,⟨Z1818,(R (R Z5736 u32 32) u62 62),Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6859,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z4100,Z7594,Z546⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5206 u62 62),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u56 Z2797 56),Z7024,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7200 u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4426 u32 32),Z7805,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1429 60),(R (R Z5410 u48 48) u62 62),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2214 u44 44),Z6554,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z267,Z3505,Z7375,Z267⟩,⟨Z1016,Z4939,Z1016,Z1016⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5603 u32 32) u48 48),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2395 45),(R Z6785 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z459,Z3719,Z7489,Z459⟩,⟨Z1144,(R Z5091 u32 32),Z1144,Z1144⟩,⟨(R u108 Z1846 108),(R Z5805 u62 62),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),Z6893,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z570,Z4156,Z7640,Z570⟩,⟨Z1322,(R Z5253 u48 48),Z1322,Z1322⟩,⟨Z1998,Z6210,Z1998,Z1998⟩,⟨(R u56 Z2852 56),(R Z7074 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,Z7249,(R u65 Z125 65)⟩,⟨Z930,(R Z4519 u32 32),Z930,Z930⟩,⟨(R Z1463 u124 124),(R (R Z5462 u32 32) u62 62),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u108 Z2273 108),Z6683,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u8 Z303 8),Z3543,(R Z7414 u80 80),(R u8 Z303 8)⟩,⟨Z1032,Z4981,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5654 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,Z3826,Z7516,Z498⟩,⟨Z1178,(R Z5136 u62 62),Z1178,Z1178⟩,⟨(R u108 Z1862 108),Z5982,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2678 u124 124),(R Z6937 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z605,Z4198,Z7673,Z605⟩,⟨Z1348,(R (R Z5290 u62 62) u103 103),Z1348,Z1348⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6298 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z7095,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3037 127),Z7139,(R u65 Z25 65)⟩,⟨Z714,Z4278,Z7725,Z714⟩,⟨Z1385,Z5345,Z1385,Z1385⟩,⟨Z2156,Z6370,Z2156,Z2156⟩⟩,⟨⟨Z181,Z3427,(R Z7302 u80 80),Z181⟩,⟨Z983,(R Z4592 u103 103),Z983,Z983⟩,⟨(R u93 Z1494 93),(R Z5527 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6745,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3639,(R Z7441 u80 80),(R u8 Z360 8)⟩,⟨Z1101,Z5015,Z1101,Z1101⟩,⟨Z1774,(R (R Z5715 u32 32) u62 62),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z528,(R Z4079 u32 32),Z7570,Z528⟩,⟨(R u8 Z1207 8),(R Z5176 u62 62),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1950,Z6070,Z1950,Z1950⟩,⟨Z2777,Z6986,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u60 Z3070 60) 64),Z7182,(R u1 Z42 1)⟩,⟨(R Z771 u80 80),(R Z4352 u48 48),Z7770,(R Z771 u80 80)⟩,⟨Z1410,(R Z5377 u48 48),Z1410,Z1410⟩,⟨(R u108 Z2178 108),Z6470,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,Z7347,(R u65 Z227 65)⟩,⟨Z1000,(R Z4910 u32 32),Z1000,Z1000⟩,⟨(R u93 Z1536 93),(R Z5567 u48 48),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6767,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z377 8),Z3680,(R Z7464 u80 80),(R u8 Z377 8)⟩,⟨Z1128,Z5061,Z1128,Z1128⟩,⟨Z1824,(R Z5756 u48 48),Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6870,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z555,Z4122,Z7607,Z555⟩,⟨(R u29 Z1255 29),(R Z5220 u62 62),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7038 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z7209,(R u1 Z90 1)⟩,⟨Z894,Z4446,Z7810,Z894⟩,⟨Z1441,(R Z5432 u32 32),Z1441,Z1441⟩,⟨(R u108 Z2220 108),Z6582,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z290,Z3510,(R Z7398 u80 80),Z290⟩,⟨Z1020,(R Z4947 u48 48),Z1020,Z1020⟩,⟨Z1637,Z5611,Z1637,Z1637⟩,⟨(R u109 Z2412 109),(R Z6791 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z472,Z3737,Z7495,Z472⟩,⟨Z1148,(R Z5100 u62 62),Z1148,Z1148⟩,⟨Z1850,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6907,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z577,Z4162,Z7649,Z577⟩,⟨Z1329,(R (R Z5260 u32 32) u103 103),Z1329,Z1329⟩,⟨Z2002,(R Z6234 u80 80),Z2002,Z2002⟩,⟨(R u56 Z2856 56),(R Z7079 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,Z7260,(R u65 Z129 65)⟩,⟨Z934,(R Z4531 u32 32),Z934,Z934⟩,⟨(R u29 Z1469 29),(R Z5473 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),Z6720,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z320,Z3569,(R Z7421 u80 80),Z320⟩,⟨Z1036,(R Z4986 u48 48),Z1036,Z1036⟩,⟨Z1712,(R (R Z5658 u32 32) u48 48),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z503,Z3841,Z7525,Z503⟩,⟨Z1182,(R Z5141 u32 32),Z1182,Z1182⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z6942 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4212 u32 32),Z7680,(R Z612 u80 80)⟩,⟨Z1354,(R Z5301 u62 62),Z1354,Z1354⟩,⟨Z2083,(R Z6307 u80 80),Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z7104,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3044 127),Z7147,(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4314,Z7738,(R Z721 u80 80)⟩,⟨Z1390,Z5353,Z1390,Z1390⟩,⟨(R Z2160 u44 44),Z6402,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨(R Z188 u72 72),Z3436,Z7310,(R Z188 u72 72)⟩,⟨Z988,(R Z4624 u103 103),Z988,Z988⟩,⟨(R u29 Z1505 29),(R (R Z5534 u32 32) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6751,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z364 8),Z3647,(R Z7447 u80 80),(R u8 Z364 8)⟩,⟨Z1108,(R Z5027 u62 62),Z1108,Z1108⟩,⟨Z1791,(R (R Z5720 u32 32) u48 48),Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6846,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z535,Z4084,Z7579,Z535⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5193,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z7001,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3205 u125 125) u128 128),(R Z7190 u80 80),(R u65 Z62 65)⟩,⟨Z776,(R Z4378 u32 32),Z7774,Z776⟩,⟨Z1415,(R Z5390 u103 103),Z1415,Z1415⟩,⟨Z2189,Z6486,Z2189,Z2189⟩⟩,⟨⟨Z244,Z3489,Z7357,Z244⟩,⟨Z1004,(R Z4919 u62 62),Z1004,Z1004⟩,⟨(R u29 Z1565 29),(R Z5587 u32 32),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z6773,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3688,(R Z7475 u80 80),(R u1 Z408 1)⟩,⟨Z1134,(R Z5068 u48 48),Z1134,Z1134⟩,⟨Z1831,(R Z5769 u48 48),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6875,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z561,Z4132,Z7620,Z561⟩,⟨(R u93 Z1292 93),(R Z5233 u62 62),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1978,Z6154,Z1978,Z1978⟩,⟨(R u56 Z2844 56),(R Z7053 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,Z7229,(R u1 Z101 1)⟩,⟨Z908,(R Z4463 u62 62),Z7844,Z908⟩,⟨Z1447,(R Z5441 u62 62),Z1447,Z1447⟩,⟨(R u108 Z2224 108),Z6614,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3530,(R Z7402 u80 80),(R Z294 u72 72)⟩,⟨Z1024,(R Z4961 u48 48),Z1024,Z1024⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5623 u62 62),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u108 Z2466 108),Z6797,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z481,Z3756,Z7502,Z481⟩,⟨Z1165,(R Z5113 u62 62),Z1165,Z1165⟩,⟨Z1854,Z5935,Z1854,Z1854⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6917 u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4172 u48 48),Z7655,(R Z590 u44 44)⟩,⟨Z1336,(R (R Z5266 u32 32) u62 62),Z1336,Z1336⟩,⟨(R u8 Z2034 8),Z6254,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7084,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3392,Z7278,(R u8 Z146 8)⟩,⟨Z957,(R (R Z4536 u32 32) u48 48),Z957,Z957⟩,⟨(R u29 Z1476 29),(R (R Z5483 u48 48) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u108 Z2291 108) u124 124),Z6725,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3575,(R Z7426 u80 80),(R Z347 u72 72)⟩,⟨Z1040,(R Z4997 u48 48),Z1040,Z1040⟩,⟨Z1735,(R Z5670 u62 62),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6821,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z507,Z3866,Z7536,Z507⟩,⟨Z1190,Z5148,Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z6018,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6948,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4222 u103 103),Z7694,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u109 Z2115 109),(R Z6326 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7110,Z2990,Z2990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2995 u124 124),Z7120,(R u1 Z18 1)⟩,⟨Z671,Z4254,Z7706,Z671⟩,⟨Z1369,(R Z5325 u62 62),Z1369,Z1369⟩,⟨Z2133,(R Z6342 u80 80),Z2133,Z2133⟩⟩,⟨⟨(R u8 Z159 8),Z3399,(R Z7293 u80 80),(R u8 Z159 8)⟩,⟨Z967,(R Z4558 u103 103),Z967,Z967⟩,⟨(R u93 Z1485 93),(R Z5497 u62 62),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6735,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3594,(R Z7432 u80 80),(R Z352 u103 103)⟩,⟨(R u93 Z1076 93),(R Z5005 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,(R Z5696 u62 62),Z1759,Z1759⟩,⟨Z2522,Z6829,Z2522,Z2522⟩⟩,⟨⟨Z512,Z4051,Z7544,Z512⟩,⟨Z1195,(R Z5157 u103 103),Z1195,Z1195⟩,⟨Z1937,(R Z6042 u80 80),Z1937,Z1937⟩,⟨(R u56 Z2738 56),Z6971,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3056 60),Z7160,Z35⟩,⟨Z745,Z4330,Z7745,Z745⟩,⟨Z1395,(R Z5364 u32 32),Z1395,Z1395⟩,⟨Z2171,Z6426,Z2171,Z2171⟩⟩,⟨⟨(R Z193 u72 72),Z3454,Z7333,(R Z193 u72 72)⟩,⟨Z993,(R (R Z4643 u62 62) u103 103),Z993,Z993⟩,⟨(R u93 Z1529 93),(R Z5543 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6756,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3654,(R Z7455 u80 80),(R u8 Z369 8)⟩,⟨Z1118,(R Z5040 u62 62),Z1118,Z1118⟩,⟨(R Z1814 u103 103),(R (R (R Z5730 u32 32) u62 62) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z4094,Z7589,Z543⟩,⟨Z1238,(R Z5200 u103 103),Z1238,Z1238⟩,⟨Z1963,(R Z6110 u80 80),Z1963,Z1963⟩,⟨Z2787,Z7011,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3254 127),(R Z7196 u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4404 u48 48),Z7794,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1423 60),(R Z5401 u62 62),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2211 u44 44),Z6538,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u8 Z261 8),Z3498,Z7371,(R u8 Z261 8)⟩,⟨Z1009,(R Z4929 u103 103),Z1009,Z1009⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5600 u32 32) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2365 109),(R Z6782 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3715,(R Z7483 u80 80),(R u65 Z446 65)⟩,⟨Z1140,Z5081,Z1140,Z1140⟩,⟨(R Z1843 u44 44),(R (R Z5794 u62 62) u103 103),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z566,(R Z4147 u32 32),Z7635,Z566⟩,⟨Z1315,(R Z5245 u62 62),Z1315,Z1315⟩,⟨Z1989,Z6194,Z1989,Z1989⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7071 u80 80),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,Z7239,(R u65 Z116 65)⟩,⟨Z924,(R Z4514 u32 32),Z924,Z924⟩,⟨Z1460,(R Z5457 u32 32),Z1460,Z1460⟩,⟨(R u108 Z2269 108),Z6678,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3539,(R Z7409 u80 80),(R Z299 u72 72)⟩,⟨Z1029,(R Z4974 u48 48),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5641 u62 62),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z492,Z3787,Z7510,Z492⟩,⟨Z1173,(R Z5125 u62 62),Z1173,Z1173⟩,⟨(R u108 Z1859 108),(R Z5970 u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6934 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z599,Z4192,Z7663,Z599⟩,⟨Z1344,(R Z5283 u62 62),Z1344,Z1344⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6278,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u113 Z2921 113),Z7091,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2999,Z7134,(R u65 Z22 65)⟩,⟨Z694,(R Z4272 u32 32),Z7720,Z694⟩,⟨Z1382,(R Z5335 u48 48),Z1382,Z1382⟩,⟨Z2146,Z6358,Z2146,Z2146⟩⟩,⟨⟨Z175,Z3418,(R Z7297 u80 80),Z175⟩,⟨Z971,(R Z4583 u62 62),Z971,Z971⟩,⟨(R u93 Z1490 93),(R Z5519 u62 62),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z6740,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3620,(R Z7438 u80 80),(R u8 Z357 8)⟩,⟨Z1091,Z5012,Z1091,Z1091⟩,⟨Z1763,(R Z5710 u32 32),Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6834,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z519,Z4071,Z7559,Z519⟩,⟨Z1201,(R (R Z5167 u48 48) u103 103),Z1201,Z1201⟩,⟨Z1946,Z6058,Z1946,Z1946⟩,⟨Z2768,Z6976,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3063 60) 64),Z7176,(R u1 Z39 1)⟩,⟨Z750,(R Z4338 u103 103),Z7757,Z750⟩,⟨Z1407,(R (R Z5371 u32 32) u62 62),Z1407,Z1407⟩,⟨(R u108 Z2175 108),Z6454,(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨Z218,Z3460,Z7338,Z218⟩,⟨Z997,(R (R Z4702 u48 48) u62 62),Z997,Z997⟩,⟨(R u93 Z1533 93),(R Z5559 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6761,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z373 8),Z3674,(R Z7459 u80 80),(R u8 Z373 8)⟩,⟨Z1124,Z5057,Z1124,Z1124⟩,⟨Z1819,(R (R Z5738 u32 32) u48 48),Z1819,Z1819⟩,⟨Z2574,Z6860,Z2574,Z2574⟩⟩,⟨⟨Z548,(R Z4104 u48 48),Z7597,Z548⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5211 u32 32),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨Z2803,Z7025,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7202,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4438 u103 103),Z7806,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1433 60),(R Z5420 u32 32),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u108 Z2217 108),Z6558,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z281,Z3506,Z7383,Z281⟩,⟨Z1017,Z4940,Z1017,Z1017⟩,⟨(R u93 Z1593 93),(R (R Z5606 u32 32) u62 62),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2397 45),(R Z6787 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z460,Z3721,Z7490,Z460⟩,⟨Z1145,Z5092,Z1145,Z1145⟩,⟨Z1847,(R (R Z5809 u48 48) u62 62),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6896,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z571,(R Z4158 u103 103),Z7643,Z571⟩,⟨Z1323,(R Z5256 u62 62),Z1323,Z1323⟩,⟨Z1999,Z6214,Z1999,Z1999⟩,⟨(R u56 Z2853 56),(R Z7076 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7255,(R u65 Z126 65)⟩,⟨Z931,(R (R Z4523 u32 32) u103 103),Z931,Z931⟩,⟨(R Z1464 u124 124),Z5464,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u108 Z2275 108),Z6713,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u8 Z308 8),Z3564,(R Z7415 u80 80),(R u8 Z308 8)⟩,⟨Z1033,Z4982,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5655 u32 32) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,Z3829,Z7517,Z499⟩,⟨Z1179,(R Z5138 u32 32),Z1179,Z1179⟩,⟨Z1863,Z5986,Z1863,Z1863⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6938 u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4202,Z7674,(R u108 Z606 108)⟩,⟨Z1349,(R Z5293 u48 48),Z1349,Z1349⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6302 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z7096,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3038 127),Z7142,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z4294 u48 48),Z7733,(R Z718 u80 80)⟩,⟨Z1386,(R Z5347 u48 48),Z1386,Z1386⟩,⟨(R Z2157 u44 44),Z6378,(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z182,Z3432,(R Z7304 u80 80),Z182⟩,⟨Z984,Z4595,Z984,Z984⟩,⟨(R u93 Z1496 93),(R Z5530 u62 62),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6748,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z361 8),Z3641,(R Z7442 u80 80),(R u8 Z361 8)⟩,⟨Z1102,(R Z5016 u48 48),Z1102,Z1102⟩,⟨Z1787,(R (R Z5717 u32 32) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z531,(R Z4080 u32 32),Z7572,Z531⟩,⟨(R u56 Z1208 56),(R Z5178 u48 48),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1951,Z6078,Z1951,Z1951⟩,⟨Z2778,Z6987,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 (R Z3076 u44 44) 60),Z7183,(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R Z4362 u62 62),Z7771,(R Z772 u80 80)⟩,⟨Z1411,(R Z5380 u62 62),Z1411,Z1411⟩,⟨Z2180,Z6474,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z7353,(R u65 Z232 65)⟩,⟨Z1001,Z4911,Z1001,Z1001⟩,⟨Z1552,(R Z5570 u62 62),Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z6768,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z378 8),Z3682,(R Z7465 u80 80),(R u8 Z378 8)⟩,⟨Z1131,(R Z5062 u32 32),Z1131,Z1131⟩,⟨Z1825,(R Z5762 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z557,Z4126,Z7608,Z557⟩,⟨(R u93 Z1281 93),(R Z5224 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u56 Z2841 56),Z7039,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7215,(R u1 Z91 1)⟩,⟨Z905,(R Z4450 u48 48),Z7833,Z905⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨(R u108 Z2221 108),Z6586,(R u108 Z2221 108),(R u108 Z2221 108)⟩⟩,⟨⟨Z291,Z3512,(R Z7399 u80 80),Z291⟩,⟨Z1021,(R Z4950 u62 62),Z1021,Z1021⟩,⟨Z1643,(R Z5612 u48 48),Z1643,Z1643⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6793,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z475,Z3738,Z7496,Z475⟩,⟨Z1154,(R Z5104 u32 32),Z1154,Z1154⟩,⟨Z1851,(R (R Z5845 u48 48) u62 62),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6911,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,Z4163,Z7650,Z579⟩,⟨Z1330,(R Z5261 u32 32),Z1330,Z1330⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7080 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3363,Z7263,(R u65 Z130 65)⟩,⟨Z936,(R (R Z4533 u32 32) u48 48),Z936,Z936⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2283 108),Z6721,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z326,Z3570,(R Z7423 u80 80),Z326⟩,⟨Z1037,(R Z4989 u62 62),Z1037,Z1037⟩,⟨Z1723,(R (R Z5661 u32 32) u62 62),Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6818,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z504,Z3854,Z7531,Z504⟩,⟨Z1184,(R Z5142 u32 32),Z1184,Z1184⟩,⟨(R u45 Z1873 45),Z6006,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R Z6943 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z4214,Z7688,Z618⟩,⟨Z1355,(R (R Z5305 u48 48) u62 62),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R Z6310 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z7107,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3045,Z7148,(R u65 Z30 65)⟩,⟨Z722,Z4316,Z7739,Z722⟩,⟨Z1391,(R Z5355 u103 103),Z1391,Z1391⟩,⟨(R Z2162 u44 44),Z6406,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨(R Z189 u72 72),Z3437,Z7311,(R Z189 u72 72)⟩,⟨Z989,(R Z4625 u103 103),Z989,Z989⟩,⟨(R u29 Z1506 29),(R Z5535 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6752,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3649,(R Z7448 u80 80),(R u8 Z365 8)⟩,⟨Z1111,(R Z5030 u103 103),Z1111,Z1111⟩,⟨Z1799,(R (R Z5723 u32 32) u62 62),Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,Z4086,Z7580,Z536⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5195,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z7003,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3206 u125 125) u128 128),(R Z7191 u80 80),(R u65 Z63 65)⟩,⟨Z778,(R Z4379 u32 32),Z7782,Z778⟩,⟨Z1416,(R Z5391 u103 103),Z1416,Z1416⟩,⟨Z2204,Z6494,Z2204,Z2204⟩⟩,⟨⟨Z247,Z3491,Z7360,Z247⟩,⟨Z1005,Z4921,Z1005,Z1005⟩,⟨(R u29 Z1567 29),(R Z5593 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z6774,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z429,Z3707,(R Z7476 u80 80),Z429⟩,⟨Z1135,(R Z5071 u62 62),Z1135,Z1135⟩,⟨Z1834,(R Z5772 u62 62),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6876,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z562,Z4134,Z7621,Z562⟩,⟨(R u93 Z1293 93),Z5235,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1982,Z6170,Z1982,Z1982⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7054,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,Z7230,(R u1 Z102 1)⟩,⟨Z920,(R Z4470 u32 32),Z7846,Z920⟩,⟨Z1450,(R Z5449 u48 48),Z1450,Z1450⟩,⟨(R u108 Z2225 108),Z6654,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R Z295 u72 72),Z3531,(R Z7403 u80 80),(R Z295 u72 72)⟩,⟨Z1025,(R Z4964 u62 62),Z1025,Z1025⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5627 u48 48) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u108 Z2472 108),Z6798,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z483,Z3763,Z7503,Z483⟩,⟨Z1167,(R Z5116 u32 32),Z1167,Z1167⟩,⟨(R u108 Z1855 108),Z5954,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6918,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4182 u62 62),Z7657,(R Z591 u44 44)⟩,⟨Z1337,(R Z5269 u103 103),Z1337,Z1337⟩,⟨(R u56 Z2036 56),Z6258,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2863 56),Z7085,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3393,Z7280,(R u8 Z147 8)⟩,⟨Z958,(R (R Z4546 u32 32) u62 62),Z958,Z958⟩,⟨(R u29 Z1477 29),(R (R Z5486 u62 62) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6726,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3577,(R Z7428 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1041,(R Z5000 u62 62),Z1041,Z1041⟩,⟨Z1736,(R Z5675 u48 48),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z508,Z3868,Z7540,Z508⟩,⟨Z1191,(R Z5149 u103 103),Z1191,Z1191⟩,⟨(R Z1920 u103 103),Z6022,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z6950,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4223 u103 103),Z7695,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1359,Z5318,Z1359,Z1359⟩,⟨(R u109 Z2116 109),(R Z6330 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z7112,Z2991,Z2991⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z2996 u124 124),Z7128,(R u65 Z19 65)⟩,⟨Z682,Z4256,Z7707,Z682⟩,⟨Z1374,(R Z5329 u32 32),Z1374,Z1374⟩,⟨Z2136,(R Z6343 u80 80),Z2136,Z2136⟩⟩,⟨⟨(R u8 Z160 8),Z3401,(R Z7294 u80 80),(R u8 Z160 8)⟩,⟨Z968,(R Z4559 u103 103),Z968,Z968⟩,⟨(R u93 Z1486 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6736,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3595,(R Z7434 u80 80),(R u8 Z354 8)⟩,⟨(R u93 Z1077 93),(R Z5006 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,(R (R Z5700 u48 48) u62 62),Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6830,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z515,Z4058,Z7552,Z515⟩,⟨Z1196,(R Z5160 u48 48),Z1196,Z1196⟩,⟨Z1940,Z6046,Z1940,Z1940⟩,⟨Z2744,Z6972,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3057 60) 64),Z7161,(R u1 Z36 1)⟩,⟨Z746,Z4331,Z7746,Z746⟩,⟨Z1396,(R (R Z5365 u32 32) u103 103),Z1396,Z1396⟩,⟨Z2172,Z6430,Z2172,Z2172⟩⟩,⟨⟨Z194,Z3455,Z7334,Z194⟩,⟨Z994,(R Z4666 u62 62),Z994,Z994⟩,⟨(R u93 Z1530 93),(R Z5549 u62 62),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6758,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z370 8),Z3656,(R Z7456 u80 80),(R u8 Z370 8)⟩,⟨Z1119,(R Z5042 u48 48),Z1119,Z1119⟩,⟨Z1815,(R Z5732 u32 32),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z4095,Z7591,Z544⟩,⟨(R Z1248 u72 72),Z5202,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1966,(R Z6111 u80 80),Z1966,Z1966⟩,⟨(R u56 Z2791 56),Z7013,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3255 127),(R Z7197 u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4414 u62 62),Z7803,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1427,(R Z5403 u48 48),Z1427,Z1427⟩,⟨(R Z2212 u44 44),Z6546,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u8 Z262 8),Z3500,Z7372,(R u8 Z262 8)⟩,⟨Z1014,(R Z4932 u48 48),Z1014,Z1014⟩,⟨(R u93 Z1590 93),(R Z5601 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,(R Z6783 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R Z7484 u80 80),(R u65 Z447 65)⟩,⟨Z1142,(R Z5083 u48 48),Z1142,Z1142⟩,⟨(R Z1844 u44 44),(R Z5797 u48 48),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2604 113),Z6889,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z567,(R Z4148 u32 32),Z7637,Z567⟩,⟨Z1318,(R Z5247 u32 32),Z1318,Z1318⟩,⟨Z1994,Z6198,Z1994,Z1994⟩,⟨(R u56 Z2850 56),(R Z7072 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z7242,(R u65 Z117 65)⟩,⟨Z926,(R Z4515 u32 32),Z926,Z926⟩,⟨(R Z1461 u124 124),(R Z5458 u32 32),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u108 Z2270 108),Z6681,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z300,Z3540,(R Z7411 u80 80),Z300⟩,⟨Z1030,(R Z4977 u62 62),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5645 u48 48) u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6806,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3813,Z7513,Z496⟩,⟨Z1175,(R Z5127 u32 32),Z1175,Z1175⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6935 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4194,Z7664,(R u108 Z600 108)⟩,⟨Z1345,(R Z5286 u103 103),Z1345,Z1345⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6282,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u113 Z2927 113),Z7092,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3008 60),Z7135,(R u65 Z23 65)⟩,⟨Z695,Z4274,Z7721,Z695⟩,⟨Z1383,(R Z5341 u32 32),Z1383,Z1383⟩,⟨Z2154,Z6362,Z2154,Z2154⟩⟩,⟨⟨Z176,Z3422,(R Z7298 u80 80),Z176⟩,⟨Z979,(R Z4584 u62 62),Z979,Z979⟩,⟨(R u93 Z1491 93),(R Z5521 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z6742,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z358 8),Z3632,(R Z7439 u80 80),(R u8 Z358 8)⟩,⟨Z1095,(R Z5013 u103 103),Z1095,Z1095⟩,⟨Z1765,(R Z5711 u32 32),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6836,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z522,Z4075,Z7567,Z522⟩,⟨(R u8 Z1204 8),(R (R Z5170 u62 62) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1947,Z6062,Z1947,Z1947⟩,⟨Z2769,Z6977,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3065 60) 64),Z7177,(R u1 Z40 1)⟩,⟨Z767,(R Z4340 u103 103),Z7759,Z767⟩,⟨Z1408,(R Z5374 u103 103),Z1408,Z1408⟩,⟨(R u108 Z2176 108),Z6458,(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z7343,(R u65 Z221 65)⟩,⟨Z998,Z4904,Z998,Z998⟩,⟨(R u93 Z1534 93),(R (R Z5561 u48 48) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z6764 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z374 8),Z3675,(R Z7462 u80 80),(R u8 Z374 8)⟩,⟨Z1125,Z5058,Z1125,Z1125⟩,⟨Z1821,(R (R Z5741 u32 32) u62 62),Z1821,Z1821⟩,⟨Z2575,Z6861,Z2575,Z2575⟩⟩,⟨⟨Z550,(R Z4114 u62 62),Z7602,Z550⟩,⟨(R (R Z1253 u72 72) u120 120),Z5213,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u127 Z2828 127),Z7028,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨Z88,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7203,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4439 u103 103),Z7808,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1434 u32 32),(R Z5426 u48 48),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u108 Z2218 108),Z6570,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z282,Z3508,Z7386,Z282⟩,⟨Z1018,(R Z4941 u32 32),Z1018,Z1018⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5609 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2409 109),(R Z6788 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z469,Z3724,Z7492,Z469⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨Z1848,(R (R Z5821 u62 62) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z6902 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z573,(R Z4159 u103 103),Z7644,Z573⟩,⟨Z1327,(R Z5258 u32 32),Z1327,Z1327⟩,⟨Z2000,Z6218,Z2000,Z2000⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7077 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7257,(R u65 Z127 65)⟩,⟨Z932,(R (R Z4524 u32 32) u103 103),Z932,Z932⟩,⟨(R Z1465 u124 124),(R Z5468 u48 48),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u108 Z2277 108),(R Z6716 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u8 Z309 8),Z3566,(R Z7417 u80 80),(R u8 Z309 8)⟩,⟨Z1034,(R Z4983 u103 103),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5656 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z501,Z3830,Z7522,Z501⟩,⟨Z1180,(R Z5139 u32 32),Z1180,Z1180⟩,⟨(R u108 Z1864 108),Z5990,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6940 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4210 u32 32),Z7676,(R u108 Z607 108)⟩,⟨Z1350,(R Z5296 u62 62),Z1350,Z1350⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6305 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2942 u125 125),Z7099,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3042 127),Z7143,(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4296 u48 48),Z7735,(R Z719 u80 80)⟩,⟨Z1388,(R Z5350 u62 62),Z1388,Z1388⟩,⟨(R Z2158 u44 44),Z6382,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨Z183,Z3433,(R Z7305 u80 80),Z183⟩,⟨Z985,(R Z4615 u62 62),Z985,Z985⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5532 u32 32),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z6749 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z362 8),Z3642,(R Z7444 u80 80),(R u8 Z362 8)⟩,⟨Z1106,(R Z5019 u62 62),Z1106,Z1106⟩,⟨Z1788,(R Z5718 u32 32),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6843,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z533,Z4082,Z7575,Z533⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5181 u62 62),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1953,Z6082,Z1953,Z1953⟩,⟨Z2779,Z6995,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 (R u29 Z3124 29) 45),(R Z7188 u80 80),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R Z4364 u62 62),Z7772,(R Z773 u80 80)⟩,⟨Z1412,(R Z5385 u48 48),Z1412,Z1412⟩,⟨Z2182,Z6478,Z2182,Z2182⟩⟩,⟨⟨(R u65 Z233 65),Z3467,Z7354,(R u65 Z233 65)⟩,⟨Z1002,Z4914,Z1002,Z1002⟩,⟨Z1553,(R Z5575 u62 62),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6769,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z379 8),Z3683,(R Z7466 u80 80),(R u8 Z379 8)⟩,⟨Z1132,Z5064,Z1132,Z1132⟩,⟨Z1828,(R (R Z5763 u48 48) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z6872,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z559,Z4128,Z7609,Z559⟩,⟨(R u93 Z1286 93),(R Z5227 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6146,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7044,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z7227,(R u1 Z92 1)⟩,⟨Z906,(R Z4452 u48 48),Z7834,Z906⟩,⟨Z1444,Z5436,Z1444,Z1444⟩,⟨(R u108 Z2222 108),Z6606,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z292,Z3527,(R Z7400 u80 80),Z292⟩,⟨Z1022,(R Z4955 u32 32),Z1022,Z1022⟩,⟨(R Z1653 u80 80),(R Z5615 u62 62),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2421 109),Z6794,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z478,Z3739,Z7498,Z478⟩,⟨Z1155,(R Z5107 u103 103),Z1155,Z1155⟩,⟨(R u108 Z1852 108),(R (R Z5855 u48 48) u62 62),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,Z6912,Z2628,Z2628⟩⟩,⟨⟨Z582,Z4166,Z7652,Z582⟩,⟨Z1333,(R Z5262 u32 32),Z1333,Z1333⟩,⟨Z2031,Z6242,Z2031,Z2031⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7082,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3366,Z7267,Z139⟩,⟨Z941,(R (R Z4534 u32 32) u48 48),Z941,Z941⟩,⟨(R u29 Z1473 29),(R Z5476 u48 48),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2286 108),Z6722,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z340,Z3572,(R Z7424 u80 80),Z340⟩,⟨Z1038,(R Z4991 u32 32),Z1038,Z1038⟩,⟨Z1729,(R Z5664 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z6819,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z505,Z3860,Z7533,Z505⟩,⟨Z1186,(R (R Z5143 u32 32) u48 48),Z1186,Z1186⟩,⟨(R u45 Z1886 45),Z6010,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),(R Z6944 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4216,Z7689,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1356,Z5313,Z1356,Z1356⟩,⟨(R u45 Z2089 45),(R Z6314 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,Z7108,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3049 u124 124),Z7149,(R u65 Z31 65)⟩,⟨Z724,Z4318,Z7742,Z724⟩,⟨Z1392,(R Z5358 u48 48),Z1392,Z1392⟩,⟨(R u108 Z2164 108),Z6410,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3439,Z7312,(R Z190 u72 72)⟩,⟨Z990,(R Z4627 u103 103),Z990,Z990⟩,⟨(R u29 Z1508 29),(R Z5536 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3651,(R Z7450 u80 80),(R u8 Z366 8)⟩,⟨Z1113,(R (R Z5031 u48 48) u103 103),Z1113,Z1113⟩,⟨Z1801,(R (R Z5725 u32 32) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z537,Z4087,Z7582,Z537⟩,⟨Z1228,Z5196,Z1228,Z1228⟩,⟨Z1960,Z6105,Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z7004,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3207 u125 125) u128 128),(R Z7192 u80 80),(R u65 Z64 65)⟩,⟨(R u8 Z779 8),(R Z4390 u103 103),Z7784,(R u8 Z779 8)⟩,⟨(R u60 Z1417 60),(R (R Z5392 u48 48) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2207,Z6510,Z2207,Z2207⟩⟩,⟨⟨(R u8 Z249 8),Z3493,Z7362,(R u8 Z249 8)⟩,⟨Z1006,Z4923,Z1006,Z1006⟩,⟨(R u93 Z1580 93),(R Z5596 u62 62),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R Z6779 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R Z7477 u80 80),(R u65 Z434 65)⟩,⟨Z1137,Z5073,Z1137,Z1137⟩,⟨Z1837,(R Z5777 u62 62),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6878,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z563,Z4136,Z7625,Z563⟩,⟨Z1304,(R Z5236 u32 32),Z1304,Z1304⟩,⟨Z1983,(R Z6174 u80 80),Z1983,Z1983⟩,⟨(R u56 Z2846 56),(R Z7068 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3327,Z7232,(R u1 Z103 1)⟩,⟨Z921,(R Z4471 u32 32),Z921,Z921⟩,⟨Z1451,(R Z5454 u32 32),Z1451,Z1451⟩,⟨Z2231,Z6658,Z2231,Z2231⟩⟩,⟨⟨(R Z296 u72 72),Z3533,(R Z7405 u80 80),(R Z296 u72 72)⟩,⟨Z1026,(R Z4968 u32 32),Z1026,Z1026⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5630 u62 62) u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6800,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z486,Z3765,Z7504,Z486⟩,⟨Z1169,Z5117,Z1169,Z1169⟩,⟨Z1856,Z5958,Z1856,Z1856⟩,⟨(R u60 Z2648 60),Z6927,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z593,(R Z4183 u62 62),Z7658,Z593⟩,⟨Z1341,(R Z5272 u48 48),Z1341,Z1341⟩,⟨(R u8 Z2037 8),Z6262,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2893,Z7086,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3394,Z7281,(R u8 Z154 8)⟩,⟨Z959,(R (R Z4547 u32 32) u62 62),Z959,Z959⟩,⟨(R u29 Z1481 29),(R Z5489 u48 48),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6727,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3581,(R Z7429 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1044 29),(R Z5002 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,(R (R Z5682 u48 48) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z509,Z3875,Z7541,Z509⟩,⟨Z1192,Z5150,Z1192,Z1192⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R Z2731 u125 125),Z6951,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4236 u48 48),Z7697,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1360,(R Z5319 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z6334 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z7115,Z2992,Z2992⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41201 ok41201)
