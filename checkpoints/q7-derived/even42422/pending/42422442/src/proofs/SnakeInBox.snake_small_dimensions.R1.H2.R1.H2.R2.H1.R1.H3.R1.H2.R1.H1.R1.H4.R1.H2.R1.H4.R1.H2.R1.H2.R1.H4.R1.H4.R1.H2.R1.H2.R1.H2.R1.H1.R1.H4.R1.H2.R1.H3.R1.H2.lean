import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 9002902921859335503928) (lf 155653)) (node (lf 15637717129) (lf 7822203197156533583896) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 139650057355316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 810731500307120152) (lf 8781713156148537688168) (lf 900803497552822404)) (node (lf 31339638579221) (lf 9297942725255005323292) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 8855446073854818779212) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657395039200706664) (lf 8707836055084459556872) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 118207768879251) (lf 10603749406) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 9297942726354516951070) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 137998104690700) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072701) (lf 7305793436785970806798) (lf 2072701) (lf 2072701))) (node (node (lf 855771350710796430) (lf 1080976073842098252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 131952938975276) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1130537658029604902) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3473761) (lf 9445840952411284226104) (lf 1597587)) (node (lf 11068316684945203691532) (lf 9298023787849274884120) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980237) (lf 123157516910646) (lf 13758980237) (lf 13758980237)) (node (lf 15638241481) (lf 675614712372822024) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 9371765730346996776988) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716100) (lf 9298167937122211463254) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16577896691) (lf 9445840926023005159432) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 1135014320024813612) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 109961766567966) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130537656418992142) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 9076861011850404134926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 532509) (lf 1144031961552699459) (lf 532509) (lf 532509)) (node (lf 8412670172896167502018) (lf 9298023799943902789678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 972885277557686299) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 9076861016248450646038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 9003074065242245660740) (lf 11074117765)) (node (lf 61027123585063) (lf 131951596797976) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630351) (lf 116561118134336) (lf 1630351) (lf 1630351)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 8265060165114212745244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1130480481410842632) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945329673) (lf 900819985864613942) (lf 48929945329673) (lf 48929945329673)) (node (lf 9298023808193998979228) (lf 138549069316126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 138005084798996) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841393) (lf 882796790993436692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10773348927598900822020) (lf 16913031292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 139649654702126) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 9003074066341757288518) (lf 10134560903)) (node (lf 16174817455) (lf 6420241642551826022428) (lf 16174817455) (lf 16174817455)) (node (lf 15101173961) (lf 112163608428616) (lf 15101173961) (lf 15101173961)) (node (lf 69826572574767) (lf 9002839845076273135624) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465157) (lf 783715955963707422) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 131951865233436) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1130512367248523272) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310421687) (lf 8781713105571002810380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 253979) (lf 12886237248) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 9371810775139363586092) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 828752501791981604) (lf 16980353181) (lf 16980353181)) (node (lf 141304224686273) (lf 1107994367903711252) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12282290311) (lf 6420178589958019465240) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1130538760896692312) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 8707836071577133973542) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 8707836081472738623544) (lf 1106053)) (node (lf 15637880969) (lf 9297942723055982067736) (lf 15637880969) (lf 15637880969)) (node (lf 1925323) (lf 9298023804341949300790) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 1153055655428358260) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 900803493190197272) (lf 9076897090125446414440) (lf 13624254603)) (node (lf 64325255864341) (lf 7527082315773431414812) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 131955086458956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952559) (lf 9445705818034183798792) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615582834823) (lf 1144003926154002462) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 8855247890182446678046) (lf 1466539) (lf 1466539)) (node (lf 1008925627905540248) (lf 1130533258238197772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852675792889672658419772) (lf 9002893891570336563214) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140077751713934) (lf 1135019269370642508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 1130512370469748792) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326217) (lf 9445561710542689075222) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 9002902928456405270596) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 109961363914776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931085) (lf 9372026953419035902006) (lf 13758931085) (lf 13758931085)) (node (lf 15906726091) (lf 972852292208459784) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 774704902311346204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 139652339056726) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 8707502790911056789516) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 9298077834343338311710) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 137998775795732) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186634747966) (lf 9076897040647423164430) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 794649) (lf 15033172035) (lf 794649) (lf 794649)) (node (lf 8412670172895966150788) (lf 8265060175009817395246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 7305739405685070168100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3277173) (lf 9445804930211334963268) (lf 1105927)) (node (lf 11142328850567594852366) (lf 139648178307096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681671) (lf 117660629778496) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122893) (lf 1080949679992627228) (lf 122893) (lf 122893)) (node (lf 35737953558553) (lf 7896161312436369653788) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 137997836255240) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513849524) (lf 8560172032700990390284) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5973155865) (lf 12214362166) (lf 5973155865) (lf 5973155865)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 140754333728788) (lf 8389369933) (lf 8389369933)) (node (lf 70927023743041) (lf 1044936275599491092) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12148056197) (lf 1144052852273938499) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 8855256909476329340980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 9003074047650059616292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 9076897071433748742214) (lf 13355835527)) (node (lf 1974465) (lf 7895981168451274506268) (lf 1974465) (lf 1974465)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 8560172030501967134728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840614172431630340) (lf 864780749256523806) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499755) (lf 9372080982320913285148) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 1130531058946473992) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 9003083041655174840332) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 7896125292435443646508) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1062939682415673380) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345024) (lf 1098997064119549972) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1368229) (lf 8855148807692109463576) (lf 1368229) (lf 1368229)) (node (lf 13490512009) (lf 9298077846437966217268) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9445795906519405789222) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 8707908139066776682552) (lf 1597573)) (node (lf 11745468587) (lf 8264952076524132401176) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1153059509825962102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 963853888912908312) (lf 9076870070726705397868) (lf 1155085)) (node (lf 9002857885867424759972) (lf 98966515908636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 117661971955796) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248952557) (lf 9445777875628221857800) (lf 17248952557) (lf 17248952557))) (node (node (lf 118208171532435) (lf 900814494413422636) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 100066161770526) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 137998238908430) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 9002902898769591320590) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813789) (lf 14227767363) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 7822239238048180518958) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 1130533261190987832) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277077) (lf 8707745990788493377558) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3260777) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 11611185293) (lf 8265096191712208519192) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1152996279987634184) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 864776894858919964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 9371810766343270563868) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 138553498501216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 1062926485121302540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410071) (lf 864790088998453300) (lf 3825410071) (lf 3825410071)) (node (lf 12953559197) (lf 9298113863140357341214) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 107756703146004) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 891795194289242132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 8265105211006091182126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7969876235535350530084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3277175) (lf 8707836089169320017990) (lf 4764803079)) (node (lf 16040452263) (lf 7084261378811794538524) (lf 16040452263) (lf 16040452263)) (node (lf 16040648847) (lf 123158187999296) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167116) (lf 7305658325498614562824) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937314840) (lf 9298113862040845713436) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8191327264458147414166) (lf 1130493675550572552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8707754992490189996044) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007063) (lf 918839888039215168) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341879) (lf 8855247897879028072492) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 70926889394241) (lf 1044942872669356052) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113556504708) (lf 7084252369413516525592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 7896071253637961613364) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1153030366660919366) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 9445840941416167948324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3506559) (lf 8781695132953935151192) (lf 1122313)) (node (lf 12282405043) (lf 6715398554930970476572) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 9298239987019668127816) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 9445615746041636225032) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 94568603549726) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 1130534357481406472) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 9445840928222028414988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 103364630364300) (lf 13422362691) (lf 103364630364300) (lf 103364630364300)) (node (lf 11806492703664705601592) (lf 8265096202707324796972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 1130504672680280102) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1153049056546455572) (lf 3187075) (lf 3187075))) (node (node (lf 1368201) (lf 6420241640352802766872) (lf 1368201) (lf 1368201)) (node (lf 15638012101) (lf 117659824472116) (lf 15638012101) (lf 15638012101)) (node (lf 7047274535) (lf 1153059508886437992) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 8560172056890246201400) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 9076861034940148318264) (lf 1597575)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 8855401025763917086774) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621353597059760200) (lf 9076428662987640897544) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217805837) (lf 10201096216) (lf 9445840982098098176110) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 7822239228152575868956) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 131955623329876) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1974505) (lf 9445795890026731372552) (lf 1974505) (lf 1974505))) (node (node (lf 118209782145159) (lf 963864884029186092) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 8855301933377975222302) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1062934733740933134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224522429) (lf 9002983963562884136974) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 794655) (lf 1080981565829988419) (lf 794655) (lf 794655)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1130538758749208632) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 8560262110191096102934) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 9445705851019532632132) (lf 4630814725)) (node (lf 15906218125) (lf 9298122867041077215256) (lf 15906218125) (lf 15906218125)) (node (lf 1958091) (lf 112163071557696) (lf 1958091) (lf 1958091)) (node (lf 62129722662989) (lf 7305586267904576503816) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3154370575) (lf 900827138327379996) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 139654083887216) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576213) (lf 7969741114352389636108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 12080144436) (lf 1677893641) (lf 1677893641)) (node (lf 16980091061) (lf 123155906297886) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 129752774836244) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 1107967979624251412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 9298167915131978907694) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 1153029267149291588) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 7969885242734605287460) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 9445705852119044259910) (lf 2617434119)) (node (lf 1433773) (lf 8855148809891132719132) (lf 1433773) (lf 1433773)) (node (lf 1974477) (lf 9298239982621621616704) (lf 1974477) (lf 1974477)) (node (lf 9298226494919463764140) (lf 7305739390291907379208) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 1144003926019784732) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 9298122869240100470812) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1130504670667014152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386258998) (lf 8781623033578455236620) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118759605084310) (lf 1008913531800387648) (lf 118759605084310) (lf 118759605084310)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 1130534358420930582) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002305) (lf 1153029265336860692) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10847144912193109418018) (lf 85772107743256) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745161) (lf 9298023803242437673012) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 1062968269717995608) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 9445615762534310641702) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370119) (lf 711652308504789016) (lf 8781713147352444665944) (lf 110511187370119)) (node (lf 16308953267) (lf 7822203199355556839452) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 116561923440716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202601) (lf 9002902895471056437256) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 84022336846697872777953286) (lf 1008893184392585246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 7527055295275178770462) (lf 1548467) (lf 1548467)) (node (lf 119311441666201) (lf 1107970729612066824) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072827) (lf 9445480641351349747726) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 963882476215304259) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 8855446056262632734764) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114587351) (lf 1130531060959739942) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1153056753127964692) (lf 3350935) (lf 3350935))) (node (node (lf 1515685) (lf 9371720692151699734552) (lf 1515685) (lf 1515685)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1099008061853302892) (lf 7986798631) (lf 7986798631)) (node (lf 3440973) (lf 9445615772429915291704) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 9076689898154307928120) (lf 155655)) (node (lf 1515657) (lf 8264925054926368129048) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 819744752580083736) (lf 9003074085033454960744) (lf 1006739467)) (node (lf 64325255864371) (lf 9371729701549977747484) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 8781623031379431981064) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301511) (lf 13087522846) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 9371729702649489375262) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 1130494775330652172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 70926889558125) (lf 7969876223440722624526) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999886538786652302) (lf 13691543628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 9372026947921477763116) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7969822184643240591382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7969885260326791331908) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 9371810764144247308312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 9298167919530025418806) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 828737101985120264) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 711654507528044572) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 7379562406379015110684) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 7231763265011608305676) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 1144008874291871788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074909) (lf 8265060166213724373022) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1153006726288506894) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 9445795893325266255886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794653) (lf 1080987066810892384) (lf 794653) (lf 794653)) (node (lf 7822338331541218279556) (lf 9371810776238875213870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 972885282054144068) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 9076897045045469675542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 9076861041537218084932) (lf 13221601413)) (node (lf 61026049777679) (lf 9298239960631389061144) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958111) (lf 9298113881832055013440) (lf 1958111) (lf 1958111)) (node (lf 110016382146554406048989228) (lf 9445408580458776805384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 1008895937198424092) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 698136016694919176) (lf 119311441649815) (lf 119311441649815)) (node (lf 134705544077493) (lf 9445561705045130936332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846101) (lf 1080963973643788342) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 139648580960286) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 138005219033108) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 882806686598234132) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044026257412) (lf 17046986878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 8707836070477622345764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 9076861042636729712710) (lf 13355786375)) (node (lf 1581229) (lf 6715389547731715719196) (lf 1581229) (lf 1581229)) (node (lf 16174915785) (lf 8265096218100487585864) (lf 16174915785) (lf 16174915785)) (node (lf 13503521126143666995246) (lf 9445561702846107680776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 9298239962830412316700) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 9003074034455920082956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 12885450816) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 8265042159511796252716) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1130504672546062372) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 1153030364848504852) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503646887) (lf 6641539518842936737816) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 8265060178308352278580) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1153059507812696152) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 8707908129171172032550) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 9002983986652628320312) (lf 1138821)) (node (lf 1044936279761125512) (lf 9371729699350954491928) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663115) (lf 7896107283534492270646) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 1153059509691744372) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 9445831971600308535400) (lf 11476787339)) (node (lf 64324987297813) (lf 7822230220953321111580) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 9372026965513663807564) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974511) (lf 8707908112678497615880) (lf 1974511) (lf 1974511))) (node (node (lf 118207768879239) (lf 1144001175226966046) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 1008925627771322520) (lf 1098955282677194764) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 114852675792889672658288700) (lf 7969885230639977381902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080612377) (lf 1144026463994478659) (lf 2080612377) (lf 2080612377)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 1130522266074546232) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 9076689904751377694788) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 8265060162915189489688) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15906611405) (lf 138550679928886) (lf 15906611405) (lf 15906611405)) (node (lf 15906726059) (lf 1044909887320129544) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730988573316399126) (lf 8855301932278463594524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 131956428636256) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 882782497342128140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 8265096195010743402526) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 137999715434516) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634616894) (lf 9445831922122285285390) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 794689) (lf 15033983072) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 7969822192339821985828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3342709) (lf 9445831951809099235396) (lf 1006706695)) (node (lf 11745452175) (lf 9372080980121890029592) (lf 11745452175) (lf 11745452175)) (node (lf 13624729743) (lf 9298122889031309770816) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 9076536749378697986056) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 122889) (lf 1080971123422527516) (lf 122889) (lf 122889)) (node (lf 35737953542169) (lf 8265096193911231774748) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 698140414741495816) (lf 135804116164759) (lf 135804116164759)) (node (lf 1103514964915290292) (lf 8781532961585907662860) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846089) (lf 13087719478) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 70927023611969) (lf 1062950674377408532) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15369412773) (lf 5829873772398985314328) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1098987168514752539) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 9076861023945032040484) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 9445831952908610863174) (lf 11208417415)) (node (lf 131954281660588) (lf 8264916049926136627228) (lf 131954281660588) (lf 131954281660588)) (node (lf 7718232147) (lf 9298167929425630068808) (lf 7718232147) (lf 7718232147)) (node (lf 17114718443) (lf 8707745983091911983112) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 864777994370547742) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 499739) (lf 7527046288075924013086) (lf 499739) (lf 499739)) (node (lf 53332287332377) (lf 1062934733338279944) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050111280234678) (lf 9076870017950147264524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8265060173910305767468) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1098968479434702884) (lf 6376054815) (lf 6376054815)) (node (lf 1157564759124213952) (lf 1108004263508508692) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11208532105) (lf 86871619387416) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906183) (lf 8265096207105371308084) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 1130537662458789992) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 9445840942515679576102) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 9003056044246666379320) (lf 1138823)) (node (lf 11745452171) (lf 98966247473176) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153092) (lf 9298077847537477845046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1908841) (lf 6789032397843495747592) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 1008889885857701912) (lf 9445804952201567518828) (lf 3020136461)) (node (lf 1098981675520925874) (lf 9297969746852769595420) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771141) (lf 9298122900026426048596) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248952557) (lf 8781713103371979554824) (lf 17248952557) (lf 17248952557))) (node (node (lf 100615985488007) (lf 918828892922937388) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 7527136360068471586846) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 1130494775464869902) (lf 778315) (lf 778315)) (node (lf 141304224719069) (lf 9445624756539425865742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 253977) (lf 14228676692) (lf 253977) (lf 253977)) (node (lf 46734412161093) (lf 7896026214343152943150) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821469) (lf 1130534360702631992) (lf 17248821469) (lf 17248821469)) (node (lf 3277079) (lf 9076680872263355498518) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (node (lf 130305886822541) (lf 7822338327135587500096) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 6124994647185017716744) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418967) (lf 7527172387765978988572) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 139653010145376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724936101522781798484) (lf 9076473701182937939980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5972893719) (lf 954870335466537012) (lf 5972893719) (lf 5972893719)) (node (lf 16980123837) (lf 117658348077086) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 138001997414420) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 972859988789870612) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 117659421818926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 1098986069003108379) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 8560172045895129923620) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 8781623065464292442182) (lf 1543626759)) (node (lf 16040452239) (lf 7526983236581629083676) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770662473870) (lf 9298167925027583557696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368016167084) (lf 8707610875103090622472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 9371900838335818137628) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 747682759421771784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 9445624755439914237964) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119309428007049) (lf 918839882200670272) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 70926084087873) (lf 1062957271447273492) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1368103) (lf 7379400274593406222360) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1153059506604736582) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 9445561719338782097446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 3539327) (lf 9003056061838852423768) (lf 4899151881)) (node (lf 12148170899) (lf 7084333436405832597532) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 138551887888456) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 7969885227341442498568) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 9297933719155262193694) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 1098953083653939208) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024123) (lf 9445408583757311688718) (lf 1024123) (lf 1024123))) (node (node (lf 120956816408716) (lf 13423370312) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575609) (lf 116559775957036) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 1099008059235991572) (lf 3195139) (lf 3195139))) (node (node (lf 1908903) (lf 8855211858086892765208) (lf 1908903) (lf 1908903)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 7449927751) (lf 1071986464089030764) (lf 7449927751) (lf 7449927751)) (node (lf 3457353) (lf 8707746009480191049784) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 9445795916415010439224) (lf 1204363)) (node (lf 59926403964965) (lf 8265006119719660945432) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 117659958689846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621357445551800392) (lf 8707502788712033533960) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 81000834017453136196747268) (lf 13087473688) (lf 9445840985396633059444) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 138552693194836) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2105585) (lf 9445804897225986129928) (lf 2105585) (lf 2105585))) (node (node (lf 6715326495144419672198) (lf 1080971124496269356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 105563719991326) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 9445705821332718682126) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092319) (lf 14362001475) (lf 6510092319) (lf 6510092319)) (node (lf 117111747322053) (lf 7822284274044454305838) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 1153059505665212472) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 9076770944255903072278) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 8707908145663846449220) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 8855446045267516456984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663119) (lf 9298077853035035983936) (lf 1663119) (lf 1663119)) (node (lf 68727060930637) (lf 7969669054559328321544) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 918823944650850332) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 9371846795140289593372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 9372081028500401651824) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 8560036924712169029644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410069) (lf 13087703092) (lf 3825410069) (lf 3825410069)) (node (lf 12684992669) (lf 9298167906335885885470) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 138004547862548) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 1153003976569045012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773132750418740527108) (lf 1135039060579942512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497927) (lf 9371954891426951331886) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 1153059506470518852) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 8560181053094384680996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 8707908146763358076998) (lf 4764917767)) (node (lf 12953444525) (lf 86871887822876) (lf 12953444525) (lf 12953444525)) (node (lf 1843401) (lf 138551351017536) (lf 1843401) (lf 1843401)) (node (lf 9298240007367613317292) (lf 7969822176946659196936) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004497941) (lf 1144000075715338268) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 8855446047466539712540) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 882790748243132424) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 9076770938758344933388) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972878684850667656) (lf 1080969474624847936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1130537656955863062) (lf 14832803997) (lf 14832803997)) (node (lf 141304358904033) (lf 972886377069330452) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10847144907794593103878) (lf 9297861658262689251352) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460469257547055112) (lf 9371810779537410097204) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 1130533263338471512) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 7969885243834116915238) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10268778629) (lf 878288798956634136) (lf 9076861052532334362712) (lf 10268778629)) (node (lf 8929043885775664726162) (lf 8264925057125391384604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 9298113888429124780108) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 9076689871766028861448) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84023517546404981246148614) (lf 1008913529518686238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 7822203200455068467230) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 1130538755527983112) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 7231952417295469838350) (lf 2089211) (lf 2089211))) (node (node (lf 2080563215) (lf 1008918477656555596) (lf 2080563215) (lf 2080563215)) (node (lf 17248559293) (lf 123156845821996) (lf 17248559293) (lf 17248559293)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 1351817) (lf 6715398552731947221016) (lf 1351817) (lf 1351817)) (node (lf 15638143177) (lf 131953475846196) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 7969885253729721565240) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3473749) (lf 9445624779629170049080) (lf 155659)) (node (lf 1908921) (lf 8855220865286147522584) (lf 1908921) (lf 1908921)) (node (lf 1679563) (lf 8265006136212335362102) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 1153059509289091182) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 819738699561877528) (lf 9076861061328427384936) (lf 9597722763)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 9298167931624653324364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 9002983960264349253640) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985504407) (lf 1134993975838007326) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 7084360459103108497438) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 1130531059214909452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70926889558109) (lf 8560172033800502018062) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 999903581552459926) (lf 13690830915) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 138550008840236) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 1153059504457252902) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 8560117995003019984918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560181070686570725444) (lf 1089541)) (node (lf 11068532857727317475340) (lf 7822320290746845429784) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832738501) (lf 9371954895824997842998) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 882780298318872584) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 878288799225069596) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258023) (lf 7527136358968959959068) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 9372026971011221946454) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 7969633027961332547596) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 1144008871808360492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 8855355976573503766558) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 1153059502846640142) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 9003083042754686468110) (lf 2089087) (lf 2089087))) (node (node (lf 6510092317) (lf 1080987068958376032) (lf 6510092317) (lf 6510092317)) (node (lf 8412634141899923931268) (lf 7822320302841473335342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 972885279906660420) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 9445840933719586553878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 9445795923012080205892) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 9372026936926361485336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1826959) (lf 8265105220901695832128) (lf 1826959) (lf 1826959)) (node (lf 139104396091627) (lf 6789140484234552836104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 1008913529384468508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558581) (lf 112160655638556) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1130481580922486792) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980628) (lf 7305793435686459179020) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825410057) (lf 1080971125167358006) (lf 3825410057) (lf 3825410057)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 140746078511124) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841345) (lf 891813885987192852) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12148121765) (lf 17046683715) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9445705833427346587684) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 9445795924111591833670) (lf 10134610055)) (node (lf 1974445) (lf 7527046286976412385308) (lf 1974445) (lf 1974445)) (node (lf 16175079629) (lf 116561655005256) (lf 16175079629) (lf 16175079629)) (node (lf 140203907735787) (lf 7305793433487435923464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 810734798842003486) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 138548935098396) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 1130522262853320712) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310192311) (lf 9076861010750892507148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 882795697320525860) (lf 6510338135) (lf 6510338135)) (node (lf 141303419248833) (lf 1044953867785797652) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515783) (lf 7084261376612771282968) (lf 15503515783) (lf 15503515783)) (node (lf 14564270279) (lf 8855355988668131672116) (lf 14564270279) (lf 14564270279)) (node (lf 15369543845) (lf 1062977065811017832) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 9003074048749571244070) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 9076770962947600744504) (lf 1204357)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 8265042165009354391606) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1153056753127964699) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 918817891968114712) (lf 9445840978799563292776) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 8264952078723155656732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 138552156323916) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177961) (lf 9003056017858387312648) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 7084369466302363254814) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 1107962482066153484) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 8560181040999756775438) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 253981) (lf 1080980466318344259) (lf 253981) (lf 253981)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 17248821471) (lf 1130531062167699512) (lf 17248821471) (lf 17248821471)) (node (lf 3375377) (lf 7969876227838769135638) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 9445624786226239815748) (lf 4630585349)) (node (lf 11611234445) (lf 112160387203096) (lf 11611234445) (lf 11611234445)) (node (lf 14832738445) (lf 139650191573046) (lf 14832738445) (lf 14832738445)) (node (lf 16040943787) (lf 1062924286098046984) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 810733699330375708) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 105563585773596) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 9298240000213807661152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 891789696731086860) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 1080971124630487086) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 8855392005370522796062) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 137999849668628) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186097745982) (lf 828744798566531092) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 9298113871936450363438) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990887) (lf 1062957274601717828) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 9445561718239270469668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3162487) (lf 9445840959008353992772) (lf 1543577607)) (node (lf 16040452267) (lf 6420178592157042720796) (lf 16040452267) (lf 16040452267)) (node (lf 16040681615) (lf 9371909865326282195008) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 9445471630853560107016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 106505) (lf 10940022812) (lf 106505) (lf 106505)) (node (lf 1405154423445291032) (lf 8855392004271011168284) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116066455) (lf 1130485978969063432) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 7969885229540465754124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462601) (lf 1144014369366499382) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1130504671606538262) (lf 8389369885) (lf 8389369885)) (node (lf 70926889525345) (lf 891820483057057812) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 7527136372163099492404) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 9445795905419894161444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 9445840960107865620550) (lf 13355901063)) (node (lf 1466419) (lf 8855211860285916020764) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9371954905720602493000) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 9002893888271801679880) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 8264916051025648255006) (lf 1007677) (lf 1007677)) (node (lf 53332287234073) (lf 1130533257969762312) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 9076897039547911536652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1946329101) (lf 963880277192015939) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 1130537657895387172) (lf 8523603999) (lf 8523603999)) (node (lf 1157564758318907584) (lf 1062977062656868372) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 15637733541) (lf 9297870665461944008728) (lf 15637733541) (lf 15637733541)) (node (lf 119310502125705) (lf 116560312827956) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079)) (node (lf 3375433) (lf 7305793459875714990136) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 9076843020541638803512) (lf 1204359)) (node (lf 15771984011) (lf 100065759117336) (lf 15771984011) (lf 15771984011)) (node (lf 12249052438445024641036) (lf 8265096208204882935862) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1621357445551800420) (lf 8559919828922833928200) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5167620109) (lf 1080947480969371672) (lf 9076897092324469669996) (lf 5167620109)) (node (lf 1098979476296319140) (lf 7084369465202851627036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206597) (lf 8855446078252865290324) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974509) (lf 9003074032256896827400) (lf 1974509) (lf 1974509))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 7822284265248361283614) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778267) (lf 1130504671069667342) (lf 778267) (lf 778267)) (node (lf 141304224653533) (lf 8560262105793049591822) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362330137) (lf 1135023662652096579) (lf 4362330137) (lf 4362330137)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 1098979474550980664) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 7969885235038023893014) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 9002983993249698086980) (lf 2483200005)) (node (lf 12684992653) (lf 9298113859841822457880) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 7896125303430559924288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 6789077433839769534472) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 900809546141335580) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 7822320292945868685340) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 9372081019704308629600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724904574675183108148) (lf 8707601870102859120652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 963869282075697204) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 9298122870339612098590) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 138003205521428) (lf 1663131) (lf 1663131)) (node (lf 141304358887647) (lf 1044917583901540372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1400995) (lf 16107462768) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 8707745998485074772004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 9002983994349209714758) (lf 2617368583)) (node (lf 131403384971407) (lf 7822131141761518780444) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679561) (lf 9371954901322555981888) (lf 1679561) (lf 1679561)) (node (lf 8855504637150434525356) (lf 9445480638052814864392) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 1134992876326379548) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 1130494775062216712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 8560262104693537964044) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101165338640520) (lf 954868679756505152) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 1062934734277804054) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002353) (lf 1071964470836232212) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 30239724199943) (lf 8264843990133075312664) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166948361) (lf 8855301945472603127860) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1044953871208480856) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 702645109250031640) (lf 9076843038133824847960) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 7379481341585722294300) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 139651399532616) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371475) (lf 963857187447791646) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 6641611579735509680158) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 1098963530357309448) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 8707601871202370748430) (lf 1040507) (lf 1040507))) (node (node (lf 120958896808090) (lf 1144024264971190339) (lf 120958896808090) (lf 120958896808090)) (node (lf 17248559295) (lf 9371900847131911159852) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (node (lf 3219847) (lf 1108015258624950292) (lf 3219847) (lf 3219847))) (node (node (lf 12416508041) (lf 94568200896536) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906181) (lf 123157382692916) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 9002893914660080746552) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 9445804923614265196600) (lf 1335435)) (node (lf 59927477723173) (lf 8855301930079440338968) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285601103884) (lf 9298122883533751631926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1621357445551784008) (lf 9002650693891923230728) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 95118293049483) (lf 1134990677303123992) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 100066027552796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 9372081013107238862932) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986913395) (lf 9076897037348888281096) (lf 7986913395) (lf 7986913395))) (node (node (lf 7895918115861830975622) (lf 11544059948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 9298023791147809767454) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 8707908115977032499214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 237593) (lf 14362894422) (lf 237593) (lf 237593)) (node (lf 117111478853765) (lf 8265006131814288850990) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 891820488761327684) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 9076843001849941131286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 9076843027138708570180) (lf 11074084997)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 1827015) (lf 9371864829330008408128) (lf 1827015) (lf 1827015)) (node (lf 68727060930605) (lf 8559964864919107715080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480971) (lf 918820090991370268) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 7822338307344378200092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 139654889193596) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461525) (lf 7231952416195958210572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972893717) (lf 1135006070465912884) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 131951999451166) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 138004682096660) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 882795691481792532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348927599370608674) (lf 16912769148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503909063) (lf 131953073193006) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 972886381565771846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 8707755005684329529380) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 9076843028238220197958) (lf 4765048839)) (node (lf 1581231) (lf 9297870667660967264284) (lf 1581231) (lf 1581231)) (node (lf 1974473) (lf 139650862661696) (lf 1974473) (lf 1974473)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 774708756708950046) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 123155772080156) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 1130511267736879112) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086115580952630) (lf 8707908114877520871436) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118759605084296) (lf 1080969471201927232) (lf 118759605084296) (lf 118759605084296)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 1130538756467507222) (lf 16980353229) (lf 16980353229)) (node (lf 141304358904001) (lf 1044943972181000212) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10847144912192639614982) (lf 9371648634557661675544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 7822320306140008218676) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 1130534362850115672) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 9445624769733565399078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 774702703288090648) (lf 9445804941206451241048) (lf 110511187370117)) (node (lf 1482805) (lf 8855220867485170778140) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9371900864724097204300) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 9445624753240890982408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87421443301523) (lf 1080950779504255006) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 123709622493337) (lf 1153006725885853704) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056435) (lf 9002839848374808018958) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572064459407374) (lf 1008918473160097859) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559289) (lf 9298167914032467279916) (lf 17248559289) (lf 17248559289)) (node (lf 2089183) (lf 1130533259983028262) (lf 2089183) (lf 2089183)) (node (lf 3482023) (lf 9445480645749396258838) (lf 3482023) (lf 3482023))) (node (node (lf 1908901) (lf 7084333434206809341976) (lf 1908901) (lf 1908901)) (node (lf 14564270217) (lf 9298239976024551850036) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 1108015261108060268) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 8560181064089500958776) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 1908873) (lf 95667712540696) (lf 1908873) (lf 1908873)) (node (lf 13758980235) (lf 105565330604086) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 864774695835664408) (lf 9003083092232709718120) (lf 11476770955)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 9371954907919625748556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 9076770936559321677832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171548823) (lf 1135014319085289502) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 977398781112287384) (lf 1062934733606715404) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 70926889558077) (lf 8707745986390446866446) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 999903581552459918) (lf 1135019264605519939) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 139649520484396) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 1130511270958104632) (lf 8657838169) (lf 8657838169)) (node (lf 3293449) (lf 9076626829067826954262) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3195235) (lf 8707755023276515573828) (lf 872488965)) (node (lf 11068532865973856059404) (lf 8855337958876459368472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906480325) (lf 131953610063926) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 891787497707831304) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 138552827412566) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 8559928838321111941132) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 819750794189783086) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 112160789856286) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 85222217662484) (lf 1827019) (lf 1827019)) (node (lf 70927023792239) (lf 9445804900524521013262) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 532505) (lf 15033720928) (lf 532505) (lf 532505)) (node (lf 8412670170696942895236) (lf 7822338317239982850094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1130522266879852612) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7231952429390097743908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696314450053) (lf 3195253) (lf 9003083072441500418116) (lf 882795696314450053)) (node (lf 11142328850567594852390) (lf 138548666662936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1958031) (lf 8855401031261475225664) (lf 1958031) (lf 1958031)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739465) (lf 1080953531236483100) (lf 1006739465) (lf 1006739465)) (node (lf 31339772813337) (lf 9298077833243826683932) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 85221278121992) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 7969876222341210996748) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972893705) (lf 12215148598) (lf 5972893705) (lf 5972893705)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 140747891277844) (lf 6241820701) (lf 6241820701)) (node (lf 70927023743073) (lf 972878680487821332) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15369347237) (lf 17047249022) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 8264961099116549947444) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130533262130511942) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 8707908128071660404772) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 9445804931310846591046) (lf 11208351879)) (node (lf 16174817453) (lf 7822194192156302082076) (lf 16174817453) (lf 16174817453)) (node (lf 131956429390024) (lf 117661166649416) (lf 131956429390024) (lf 131956429390024)) (node (lf 17114734831) (lf 7969876220142187741192) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840616371656237074) (lf 819741998096760862) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516157) (lf 139648446742556) (lf 516157) (lf 516157)) (node (lf 48934106505241) (lf 1044920334828765192) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050111280365782) (lf 9445795892225754628108) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269907) (lf 1135012667535679552) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1062939679260966939) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124345056) (lf 1062968266563715092) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8486322024707295297670) (lf 7526983234382605828120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 112162266251316) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041038983332) (lf 1130533264412213352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 9076861025044543668262) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 9445705844422462865464) (lf 1335429)) (node (lf 3154468875) (lf 7379508360984463310872) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1153056754939986038) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 954846689523949592) (lf 9003083094431732973676) (lf 7453250302387237781643)) (node (lf 846777897163571364) (lf 8855247889082935050268) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134704470319301) (lf 9372081008709192351820) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175177961) (lf 9076842994153359736840) (lf 16175177961) (lf 16175177961))) (node (node (lf 100615985488019) (lf 864785690951942188) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1153059502712422412) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 8707754993589701623822) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362330141) (lf 14228414548) (lf 4362330141) (lf 4362330141)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 1062950677531951160) (lf 15101305049) (lf 15101305049)) (node (lf 3408145) (lf 8560172038198548529174) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 15906218155) (lf 9298077831044803428376) (lf 15906218155) (lf 15906218155)) (node (lf 15906480269) (lf 8265042170506912530496) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234301610) (lf 1107960283042840584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707914) (lf 864780749122306076) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 9372026976508780085344) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 972854491231715340) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677910025) (lf 11677491246) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 138001057775636) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 882787994900283412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 1135030259721961539) (lf 319523) (lf 319523)) (node (lf 47833655336967) (lf 9371900848231422787630) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 7305793448880598712356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 8560262136579375169606) (lf 2617319431)) (node (lf 11745419407) (lf 6641539521041959993372) (lf 11745419407) (lf 11745419407)) (node (lf 14966907023) (lf 8855446067257749012544) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 149534520999944) (lf 10469531676) (lf 149534520999944) (lf 149534520999944)) (node (lf 1405158271937331224) (lf 116558702215196) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798002144061571270) (lf 738675560167014408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 8560181039900245147660) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119307280507017) (lf 900825483422752832) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 8264952087519248678956) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 70926889525313) (lf 972885277557686292) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125906229502117) (lf 6420169582758764707864) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 7822284277342989189172) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 9445804912619148918820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 8707908156658962727000) (lf 13356032135)) (node (lf 3691421747) (lf 94568469331996) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 131954818023496) (lf 16309199059) (lf 16309199059)) (node (lf 17114718383) (lf 9076680864566774104072) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 900806791725080606) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 8855211861385427648542) (lf 516147) (lf 516147)) (node (lf 12691792317210438565912) (lf 1071941932593037320) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1144050110474928310) (lf 9445831921022773657612) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663780156267462668) (lf 13423108168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8657575993) (lf 9371864818334892130348) (lf 8657575993) (lf 8657575993)) (node (lf 15101321431) (lf 1153059504323035172) (lf 15101321431) (lf 15101321431)) (node (lf 1157563658807279808) (lf 1108013059601661972) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1515687) (lf 9371657641756916432920) (lf 1515687) (lf 1515687)) (node (lf 14564270277) (lf 8265105214304626065460) (lf 14564270277) (lf 14564270277)) (node (lf 7047274567) (lf 1153049058358591592) (lf 7047274567) (lf 7047274567)) (node (lf 3408201) (lf 7969876246530466807864) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 9445777902016500924472) (lf 1335431)) (node (lf 8633859947400709554314) (lf 7379562404179991855128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124496039062568972) (lf 116560447045686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960349040712) (lf 8707493781512778776584) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167751181) (lf 10939990040) (lf 9445831973799331790956) (lf 5167751181)) (node (lf 1098981675319574692) (lf 7527091322972686172188) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952553) (lf 9076861008551869251592) (lf 17248952553) (lf 17248952553))) (node (node (lf 118209782210711) (lf 954857684640227372) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 8265006123018195828766) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 1130531059349127182) (lf 679963) (lf 679963)) (node (lf 141304224653501) (lf 8707836058382994440206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 532511) (lf 1008923970718318659) (lf 532511) (lf 532511)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942040) (lf 1130537659237564472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 8560181045397803286550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 9076770969544670511172) (lf 4630683653)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (node (lf 1663175) (lf 8265060184905422045248) (lf 1663175) (lf 1663175)) (node (lf 68727060930661) (lf 7231799291609604079624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080497675) (lf 900805692213452828) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 109961632350236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 138554572243056) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101521842143284) (lf 7231871351402665394188) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 48929945346057) (lf 12080930868) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 8855446048566051340318) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 138004279394324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 1062931982679457812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 16107044931) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 123156980039726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 1153029265336860699) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 9445615761434799013924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 9076770970644182138950) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843405) (lf 131954281152576) (lf 1843405) (lf 1843405)) (node (lf 9298240007368015970476) (lf 7231952413996934955016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 945853788618670227) (lf 1135014318951071772) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107974297) (lf 117658213859356) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061472918) (lf 828747552714588168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798732086116386390070) (lf 8707836057283482812428) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118757524684936) (lf 1008911880586788928) (lf 118757524684936) (lf 118757524684936)) (node (lf 8523341855) (lf 7084369473998944649260) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1130533258909286422) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002337) (lf 1107993268392067092) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 56628540203047) (lf 8855139800492854706200) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1130531064315183192) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 8560172046994641551398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10268778631) (lf 878287699444989976) (lf 9445777919608686968920) (lf 10268778631)) (node (lf 12282388627) (lf 7527055294175667142684) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 8265096220299510841420) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202605) (lf 8707754990291166740488) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 123709622509721) (lf 1130537656016338952) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007731) (lf 9445471634152094990350) (lf 1007731) (lf 1007731))) (node (node (lf 990895282651873420) (lf 954875276826345539) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559225) (lf 117659287601196) (lf 12953559225) (lf 12953559225)) (node (lf 1827031) (lf 1130522264866586662) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 1108019656671526932) (lf 3293443) (lf 3293443))) (node (node (lf 15637880999) (lf 9297933715856727310360) (lf 15637880999) (lf 15637880999)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1099008059235991579) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 9076680890955053170744) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 9445831945212029468728) (lf 1597579)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980293) (lf 8855446061760190873654) (lf 13758980293) (lf 13758980293)) (node (lf 16175145189) (lf 9445372551661757775880) (lf 16175145189) (lf 16175145189))) (node (node (lf 112710479093899) (lf 1143997876692082712) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 9297978754052024352796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 123159664394326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395719213236274) (lf 9445831918823750402056) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026205551489900690) (lf 11543273516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389140541) (lf 9371810767442782191646) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1098963530759962638) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 9003074035555431710734) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509797401) (lf 1135024762163740739) (lf 6509797401) (lf 6509797401)) (node (lf 117111747289221) (lf 105564793733166) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 9445777883324803252246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 9445777908613570691140) (lf 13221568645)) (node (lf 61026049810471) (lf 9298167903037351002136) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958087) (lf 8265096213702441074752) (lf 1958087) (lf 1958087)) (node (lf 62129722466349) (lf 8707538817509052563464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 954848888547205148) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 7896125283639350624284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 698134917183275016) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 7305739392490930634764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 1144013269854871604) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 9298239963929923944478) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 134150821412884) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 891802890870751252) (lf 2105473) (lf 2105473))) (node (node (lf 10773348923200854310916) (lf 16912449603) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 138550143057966) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 9445624768634053771300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9445777909713082318918) (lf 9597689991)) (node (lf 1974447) (lf 9371657643955939688476) (lf 1974447) (lf 1974447)) (node (lf 1974497) (lf 9372081002112122585152) (lf 1974497) (lf 1974497)) (node (lf 69826572574823) (lf 8707691939896383438856) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 774706001822973982) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 891797947497889800) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 8781695091172493295628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 237595) (lf 1080971125838446656) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 105564659515436) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 1153059503383511062) (lf 14832738461) (lf 14832738461)) (node (lf 141304358772929) (lf 1062958370958917652) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12282355879) (lf 6346391613663047041048) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 8265042163909842763828) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1098997064119549979) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 8560262118987189125158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490135177) (lf 810737553325326360) (lf 9445831962804215513176) (lf 13490135177)) (node (lf 31339638579237) (lf 95667980976156) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 117661435084876) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395039200723052) (lf 8560262102494514708488) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 100615582834835) (lf 10940039198) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 95668115193886) (lf 2056381) (lf 2056381)) (node (lf 119311307448473) (lf 1153059502443986952) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056427) (lf 9445561706144642564110) (lf 2056427) (lf 2056427))) (node (node (lf 105014031999119) (lf 1008918479804039244) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826975) (lf 1130534359494672422) (lf 1826975) (lf 1826975)) (node (lf 3514795) (lf 7231952421693516349462) (lf 3514795) (lf 3514795))) (node (node (lf 15637880997) (lf 7379481339386699038744) (lf 15637880997) (lf 15637880997)) (node (lf 15638012041) (lf 138550545711156) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 1153059509154873452) (lf 16577798375) (lf 16577798375)) (node (lf 3375445) (lf 8707755016679445807160) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p27980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135e13e86ca89ab135429284d6a3a711fc1cb51d18bc2124c1fb40fb809a03ec0008074a39f0a9c8dd48358faa20d430a51cd8bee12ac1da51cba35a014441991c980ea1e1e40c8786857f182c03183c2857b0af418082bea38f00ec8c7513b835a44ea8e2c6c504ea196a8ddc1af2375470e0d782a103ba454430d51c18b7216b48dfc4c30785046e0068009023546f6004811ca37717c402c81dca37306bc068812d053e077407d91b78f5e1e4e41c87928533072414ac29905f20a528dac5770772133a8d9c55b093543d62be86670e6d1b3e1b490f482470fc42eb8622823f048c00a811e8d931ac4567465b8d9e169436446578cb6168c32b51b18de6152404b87210c82089c8d7c8610f6f210c3db51ad8bde18628d5c20d0491216e2f281d08f7b0834330824910b621743de51a98c4e19c28d3c0850151469635086c6a3471a848d0c5e10d8d061e17e82f70aea061a8cfc0bd0045079e1b1836703cd46768ce8a1d032e27a28cec193034e2c628cdc361056d46662d085a30ce1462e0cc89e0a177092437a90ba8f6b462c3da51978c321dc63b8882c837f06b4018821f037d4656350917ea327021406251918aee14da8c7c085015946360d586ef8352287a375c6eb0b5a1bba8c5c85d10d5434e0b290d30a6d46268c48a3b033227a28c4c19303522cda8c3c1b322f318340f35173a2f206a48b95131a26206744eb818d13d146168c189d9031a27aa8c1c193033a296a439c873230306a40d38c5090e7287c0d58a3c8fbb21cc3e9c2f50fba1f4a154c2a90f8b21b442987c4a2ff181439886e8a2fb06a48bdc1a313b145e68b98193167143de1b390f6a2ef45cc8bac193034e2c6a8b9c9eb033228f28b8d16d22df06740d38aaca2db27640d08a1e82ef058c0bb49e586b619c24e5c9e5034e065c0d089ca93cb45b44e8818d13c945b60c9819d14a1286e50d916b835645a60d18aaca2cf44b48b2cadd033a28f28b1c085015545860b481630155211e42b8846a2bf113429b47e5854207723b8c7710fca0eca8aec0170b79456e2fd83b387060eca8acc7a5109320e4424515784e20c528aac0d5097611e28a9c8570f09454685e882ca29f1f9442a8782a29b365c1428d40a297121442f880390a6200a857c6f3215d0fde1c483f7229300fc1d351478b7a1bf43528536a28b0d1c1b8439587020e528a1c8550fc945060d681be8e131bcc384513f80c20202796c139025e05147964d279a4e332c0948cc69a4f04e40978d26a27b1bcc19287088d471bf43518536a2770a142e38035038144d62e283d30c311f1e16687ab8f5621543e340b38b020dac39d40af815e002c05950c186c6430235ec6fb0af21b9439c46b98d7a1ae42de472186521904386418582ca0612287c6fb06be15cc3af87390c0a0ccc2a987210c4e1dca20ec5732269105e20b850f083944e629d84e90b1144de2a4863b215d44d637d875f22670d7c39d513193ae064c52c512f99561d04659512d835244ae0d18199139532be6578c55189e1d046294cafa25632bc3a28caca2571d243a78cb4943744ac4ea81a1143544ae0ce81a715511dd62ae87208ee71be438f87210d42176c2de4421800e1dd43b94089811210840565129a152206a893c3690e7944962eb83a0a247171c0df47a987161ea2890c10d1451125626083c2891f123c24a8536a23f17ac33c861aa23b1a8488dc2b10dd9446613c8314a22f1e843e451158e4e19e465c5113843209aa888cb6d158a025c537473d8df61cf23e5c8390f95443e3938c2ca21b0e240d880450045442e2ab85368993442430c443d886e10f42648536a2131e8441751078bca01141d247e190321f823d0c8570f41441635086ec8f53130c1f283c28ef31de43d4408f82d2023a881c095012e29b2406c8391019440629083148c131bec0f386090c1a1cf287fc1b303cd43f619d90fb8ab605d287cc557093143de2bf81650186061a875c16321d543d637d857d0cde1cea427c1b30c1e079a3c5c84f0f151a062e285c90d0143ce2ad84a0a1d3058c874479190721e4241bc84f106d43c635086c4a1df1be439050ed90ae1f7a403c869100d202e42e87b48ef71dec40550e182c64382875c55f21d30cc40bb50e78fc220643d350e58aba10d23cdc55f0f3543862b090e0a1c71f7c42b882ea1c30cfc0bb50df8c4e194a433c8670cfd43762ff8622a1b71684374477f8efe218a865c6050dd1219e433886910792106193863d10c219fc3bec77d10810c9e19390caa1b3028c0bb50d7836a06dc18a464f8df20cf43278722a1870d14861479790ba1e5a86ad0c906e1434e06a81848f8321743e050d1871a0e3c29b50cf88d212c2052c0a5039a08ea856d0ad0d01433631e8226a197153431e870ca19342ac3ec50c7866e05d2862c1a70342274a861c26f055143060b28105030942fe3cf90bd90aa1eaa3edc87306e21e063c087daa17742ec396410980ee04240ad50bb90de1efe42187bea1730da41ad8768a16f092441e87bb90d21eea85ac165030d42ce236849aa163072410550af8cfe1c34856c83f2157217442d479d90d21e72854c86910cd1e6e0b180a7067605da3bfc77f0f352db6049809516d9429e19f90a58ac205d2851c5b30b5605940c2810721430414376417582c605d284fc07f02b94276317830f0a6d) (q (ReplayFast.packedGroup 6 0x418c929926ca5033dd41019019040e421402f81f11fce49e483d81fb1f9649ec89d87a1105e49b41e69270a4f300fc040812723a2053c93c527f8f221e92264c4c924fb081c842527b8be249ba264c1f1040607ec7e58fe72032171c2f88f75099244ea93ccfa11eea46ec84a5277866e49d62af8174a4e70f24938c44120c549be0f88fe6a4db07ec7e585c70c3149ae0279222a443016c910422984520bd63db82f4a4d309c414752678b561942932c087042d498e1ae91caa4c3157c922525f86ca0c5292ec5530e35496e2ee8650855b0ab4090525980b2480292bc54f093149569298598a3b717bc8ed5253905a49468a1915aa3bb17bc1d985c523b9493e2c090b4a49b0a6c376524b8b9a0e5a219d22708660ed2924c03f248f175c1d25245866205d28edc3b323b61662921c29f09411a1e3438622a41717fc905461d8abe05ca30dc1730abe0e8a2ccc61d0b32186a203c407011d49062bf8182a47f01848e6523da462171401b882f21da0e5a91dc5f103b548c62e28616a45b181c1e1521fa3d2456a909c5dd0749483e2ba90b4a3db15540b951e98fd61ecc0ed51e38afe0dac85a51cd823a04841b191cb8afe42d28e1c60f078546c630083c2a26f434491640f98be203e2891c5f1238543661e891caa19b1bcc89b48418de62102861c5f1246142762f991ec90d3013c907485d865246c2304c1b30c11214e37f909c90a30ca48664845871248ea421c3cd243d20e60279212905701748f1482987064732412c05d23d1208e0d691228e431bcc390450f8a1e107240cc55f21b11c3e379870e837b06b40de41c3835a070a0ddc1ad037507060d681c082df057c0b7439987020e6240bc2c5218505f60b0817c876b0e0c1da41db835e076a0ecc1af03b11ca637a87288e5f1bd4397472b8dea1caa193c6f3064d1c2e379870a876f0e0c1db470d8de61c32396c6f50e591f4641287d08ffb209441147d5904a1ff23c4c7d50f11001e40c80068fd320643f447fb90861fea3f9c8430fe51fc642987f08d3f217434f47cf90ba1f3a3bbc85d0eed1fde42e87f6901f21a440747c390d21f0a40ac83910a11a7e422869e8b3f20ac2cf48139052167a28cc8130a31204640a8518901f203c28c47d1902e14623e7c8110a310bd63e882f48eef1f3c17a40078eee001a8ecc7110bb64762903c163240d215e02b8856a38301b48e051f380ba47ca15fc38b057d21561e7885483cf06cc0f3485b8362216a0dfc5cb037d45561c79154a1eb1bec87a515b80ba456a3bac6f90ee944ce37d9132a24b0e2489247a980da1ea206bc16701ad1aae37e86aa842f06d410b47378df61cda39cc6fb0e711cee37d873a82e3058c0b8417382c605ca0e8c1b103a10e8e1c483a287530e241d4462f8dfe18ba38fc6f90e3d1c7637c871c8e371be438d43c387160f0a13dc1b704f511e61c78478830705940c1418982ca06220c0c16503011c8e37c8722874b0e241d243a187120e8290ac57d242946e630591b8849706d412546bd86ca1af2059c6fb0165213e037884ea20f0e24883464f8aba193a91dc42907490ec62f7838323ba0ec291cc46d099d454607e8022a1c70f4c87141dd8be206bc8a881dca3a70f4c8e943ed87da0e2c26082bea46f189c32844318bba10c23d9c7d50f6548d628e84cea2f318148bc52338bde1dc2871c037226a438c8e952318fca45468a88618a45f476c30b480190ba20028e9c3810b8a474a910c383244148b6351853701aa11e2915c1af0486076a1cbc381072d48a62e18618a44f06bc0ee5201835e17c4900424b8c56092a912c251056947b60d78857048647b28bcc7310dcd0ad603581b3056a45e2911c029028201d2910c4a70769487e2e191aca43b18a429b521b8e0632da90cd0e32359485e2ed86270e22194290ac66f224d0fae03683ea889f113c29b51b9871601b426683c28f5701648dc42cf8f560b3a909c13f0512483a908c4050a6d483e15087c70fc9198e331883b8f661f5441d520d8fca1a74425c7b30d6a1f5442547cd90d21f3417a43e18c020f82905c6a10dcd47a614f91f2894301748f491f2893b127428e84a08bef01742fb520980ba1f948f4d1e90f650e9e1c483a6a40f156c0b952058a5a149c267520385461b6a900c29f03b910c61c48043086117de2fb84330fc947fe02891eba3d601d23f2c1af0fc947f63538314a37f128c37543eb8c020e2c1f591bea3f711c429b51f98b5e16c401151e387060a9c8e691f30867478c3f4443188660e92211c431084614da1f0c5d707c147de2628120892b0e2c2ff83eb092947d62f9866290af17cc1d9424b849608bc045821690ab01442fb482790ae209c2cf484d90aa21328ebc1af009e1f962fc87e4a2a7189c32a43e187c2188a3efc381005a0e5a36ed1d70ca11b668a987de8b3b1b742ce86d8a3ab00b48ea51f3835e17ec0ee51f1853647be25186eca3db1fa48f181daa3d71e248f4c7d50fd6456a2fbc3830bee12941da51e786d616040c24835906a1eca8ddc29f05121f1c8dd51b7801200642f08493074d03e60d78131053e03e48db81dca3cb1bac37686050839478e40c87b0a2ff1814398917f23c316cc33851df8b82186225fc4bf097614da8eec61923b7450c41651d98ca6475e2d986c4a3ab0e042e6847d072d45261c583e32291) (ReplayFast.packedGroup 6 0x34e48f592930796376424a8dc4a6df17449428d38a6db341c10380cd19d54dae0b38169036601bc011535fa6be45029b4c54d06561c329b3ccdf079a4d6c9a38ce2a6cb4d6c673514f826e129c8a7536382c605944e54dd5a6c637541e483d31b794d8e6ce8da9079a368a6eacdd51b814d162ee803f07e64d126eac3c71ba94d661f79358a6c3174c32a85ab0c454d7e85f81daa6bb4d741e783cb1b454d766ce83d51b794d6e66f83c919b54d4e2ee9352a6b3124c1d053578b6619629aac45d25854d4e2138684a6a301441da534f887e337a9a6c5dd26894d2e0b38165098604729a4c5ed0c314d1e2ee83ef268b109c1d2534380a24d060a58074a3f3059c0b491f8a67f16ac32c533d97fe4cee3a28c00a673059c182830b02ca0474092815105714cde252914ea66b19d430a533382ca4b0a998c4411a314cbe20883d7072935966b28045007e333a6b2ccdb007a3592331c66303b54cb60b4816501894cae3d0882f0c2929460d58a50a65317742ed8496822b044408a8022a64f0d8c2bd811703094c962b2856718994c8e2d685a10d954c862bd8107030508ae2bd81070309089611582e904494c7e279849894a3068c0cc8a50a63b068c4575153880a10d2342c68522a54c6e19f871ea5db158497653198afa1ce298bc5e303a14c562bb83bf08a54c4e19b81708e4314f495e872086d319a41b4531197c20b14607530f8216056a1b4c3690e754c362aa90c6a6170cfc0ba52d1867e43842178774a5874b0c9688b20a6130d7c3af9300a5f7154c97d5307812205c242ec20d10b94b1e23a80d6a5872c849638b21255e4b0a982c3330ec63942981c33321dd4c0619682e106fd1226244885ea5ff15cc2cb52fd86be1d641bf52fb8ec643ba8f0c5ad23c14be62a4870ca5ef1a9423c47c5865a0dfa397c7c50e5d4bd62be9132a5e7398c0658efea54f153c95352f1866205c2977c20d044d4bb619f90eea5d7152439052e9867e43ea244c8030911204e0038812a5cf0d2c39552e5864a1ac438552bb90ce19fc28992bb107d4b8e33090cca5c309cc14752df838a0a3a96ec6610e594b6e86a870aa5b30dc4864870ca5af4a8c20952d58ae61d5c2cb52d38bc20e92968c19718614b3e23880d6a59b15540ba52cb85ca01dc0ad52c9838a0a42963c19918d14b162b784f70b2d4b0e0c68ab6a5831984433529f8b4a4a7a95fc5710b2d4af643187fd0b11219e433872ca5771fdc20c52b98aea43023eec6f50daa09bc3ee52b78daa328a95ac64115c54ace40184848fbb1f7439752b1891a14da957c55524894ab636a872aa55709bc3e652a78ade4a9a227c44f08254aa6071816ea54f13c42cb52a58ff61e62951c7d510c54a862ed86c7253f16cc3284f7b8aaa43a2728c35905b60dfa719cf7b1ca2017402d8e329ca33dec72880591c713dee026804f00a23dea8a7c04f079e17ec03a914f0769406688b828720314a762ea85d720814a6e2fd81da9e4315ec0c244c98992111c79051d38ae61ce236cc02924461b648e9524b8906492a219c4a3053610ca94cc5f10c314a5e2f89134a52b2904523874114914a4e01483d524dd4a2614281ba9e434a4c7904ee58bca3b92938c57b216942561e28622a1231f2c1665085901212b283dc0430745418e2e18029027e43621d4c5e5008a0ea2821c217062918b631682169fcf00b403a4fcb8ce616627d0c5b30b461b2a7bac5c70bd61862772c045074d132626492891dc93a5e21b84bd897a12dc29b44c99fce42142648e9721220f141e883d907ae418c83d9043008610a49489107074616fc2d085e11f9611ec3d4909500563dd47d0828b02560344074c0e9038142469498f21212249c2949c4c901963a5a91dc24324754a461ee8844a51b04ac03a5091a122132474b80511fce42142f583b309923a5c02887eb0f124a3403a81391ee94a362648e9700523dd2945c5d707e221160218844889f1fec408444b8896113a88bc287222d49fe2ea86229fcf132474b8fe7019a3b928f5c5d10729445e2e781c0a21309c415d5019a22e0b32074d27f01d13f9e1029019251642440f98fe70bea132474b804f03fa3f2c015928d03b6090c790844120c644248f5528fa4a21e0a946c4c91d2e00ac3d8878700ea44249469062a213132474b91090796010c821528d89923a5c22080cb1e414a2e26481451d2d4a2626480cd1d2d44262648e97078a0f2c8845287829e44fa917d22f07654a1601b828503814a0e02c829f244d4a0602e85f10b8a0f248cb527d80b647728c8c039079246440e0527ba4f620ba93cc10101ad46463d0882f23591f8e23691908ef31f8c3bc81c0a4df11fc1cb526d850a44ec88b82d0a213410c2eb88448d0f17f434344c9a4de13247ba8207040607ec84290191f9617c489d910924d913262648f2100aa3dd49408203203249e4821803703f63f2c2e8828503821e7c85e8207210a17c490083c903b63e8483182430f52181c8485279a4f207ec7e552799eea0f1494082032032474484a828909923c8402a80350b9e07043cf90bd24fa49e490080611f414a062648f2100aa3dd483d8207210a0f342f89063040607ec80c8fcb22761e7c85e81db048610fc848527b8f420702939c57f03091326103908524f6410c93984c8a4f7081c842927b03e23f9c94083c507c6))) (q (q (ReplayFast.packedGroup 6 0x339c0f68219047200c21f3ccdf0d060f9c1e283f119a6456c0f686270fce1e841ff816719ce07b49a99161043200c61198cbf199e00c441143ff83da336c22a83ff043208cc8f443f183da0f9c66f868307e206cc31382fd0a460e242ee877308aa1942341c3e7078a07b434188b5847a094490c8cd287cf059c67381ed07ce1a0c11e8251087e334c66f85f100ba076c6fe87ad26b64d9c1e487a126a600946b2821910450f9e0f6862702ce339c999843f26b617741f3468f88fa319229ac29f03b90fc666f816719ce336c9ad85c5235a20b49288cd3244a49f466543e787120bf42919367001e1dcc213865082cf07b42e9868f02ce17f484a81ed0ba61a3c0b381fd199e17f431383e719be07cc669915b0fce22d466d83f10c45059e0f983e719be14d429584532486081467c8cd30bf601740b383050616059466b82b90fca1ec43f483b7094612ac665926f80ca0492921c3e70a6a14ac22981f319a6337c0f6868f0ba605a40b285ff24de03140328ccb0c460f14102924319ad49be2ff83e719be07cc669805d03da1a3c2e9823d212a37f290fc29f23d705ec57b48b5807243b43d091eb2392103c10c88b4a1cf1744873521980ba37f2873c03921cd427602e909c8ef3492c1458778a3d3333c8e4c0390ba245028aec01922b9439e1ca90e7228144368e487a69bfb17ec90f43e78c020f9c0f64df98ba24a121f3c5d30d1a0f9c3114df3885e02c26f2c5c507291a0e31387310d0619c26ecc3dd269937161ee8dc1884e441a6d6c7111b530df43b44d8f854e12a460d424f849e330a6bdc239085e02ba6b4c16d151d1b6627f86d89aab37041e58da89a7304340ac48c59a72063c0cd88c49a7322cc0c889589a33058c0b28d06834b23b445281a511f5341e68388ed03422292683c18d032e22ca675c16302ca230c0c688f6916b1a3c2e986548db305940b1916687ff0bf429186570caa176c38f43e982ce05a42da85b7004507b645a86d919d60fa46e283ff1bca44346d681ed1ad217441e29219116a1b6467583fd1bb244346d681ed1ad2174401c83c524de34e236cc6d91b8a01448868dad03da35a401c88b5078a341c03a812702c605948c24d07916a34646ec83fb1bca1b646e285ef00a244346838dac9a331b646e28051221a36b40f68d69007222d41e2852b0a62136c68c8d5509a204dc03a88b500e21b6488684db080237146d681ed1ad2174401c83c505fa148c3c2878321da450c8ea839710aa48846fc847b1bfa17cc2ea86a1241637cc362873121dd346645a80710db2443426d84010196346403286d91b8a014445a83c503e635ec2fd91e89223051c03a46d99a7222d41f38de507ca37648868dad078a1b64025933083db22d44888dc507ce07b2683d35f0f05244645a8d8f1bb20fec0f6cde503da00f467580090082341c8868dad018e244468c4d8f83da22d401e83ab221a136c0fe840083db44346d688b5078a4a4c6f283ff07f60f9c6758dd91b8a00b402881ff1b1e07b40a58075251e35ea949c8b5252633ac1f48dc50bde0ff46ec910d1b5a438c69c424f80ce093c9965293819a4a4a9afd14326dd4a4e45a816302d2341c22a80aaa21b4d7c45a83f319d60fbc6ec8d3902824a4c6b4816902ce443401383dd1b8a01441f88de50bde0f140b280750f0642f48a193512442128c6aa806b1af647cc14d81f902ba047a949c8b507e633ac0138d39116a0fcc67583f11bca171c1ee8dc507de37640a090d8916b22d400492931b5a4ccc9b58d1900d2017c0328dc519d635541e883cf1bca376494585d7236e341c1d38d391bf207f4013847b01a204ac6b480e98b9e0a2c074536ba52636b48b080c91a0d4d7e8b08d06a527059496188b5001200649498ceb07ae0f2c0168de51b8a18049b5806d1af635540fe8d690d32081493f8d8f1bf204d414f9018a52722d40318dc50792081c6f248b5a52637949af8d07116a36b448880c91a3124460b48165088203146e2824f0bde0f246bd805d23d122d69af8d0725263794187816705fa058c0b48389221a08ec9b8802326ea4dcc6ec9377087e37141e688b5012624429bbcd19036635ec1878163060a37cc12b82431156024c4865373a6e633ac9b882031b1e0204093816902ce0e2401181b31af64a4c6f291d1250e37e469c91bb1aa94dd69b98ceb26be4dc41018d8f252637940b48167221a35a41c48023036635ec2f88d07006211049968dc5047a01748f481db079a1eb46ec87a123a2445c6fc5373a52637940b4816707124dc401181b31af617c402793731a3211046e283d123d14dce9af80c71a0d47a60b4816523d14dc60b492931bca00fc675935f1a0e05949b88dc50bde0f4402880c71a3247a6062823d049e0ecc8f48d7aa6e300fc675935f1a0e11040638d18a6db17849ac535fa52637940b291611b5a4d7c01d8ceb07ae4b0a9afd2931bca4db46e2843f1be617ac1c591611b5a17140b3816302d202a49b58023088208646bd81b11a3235a402a824300724d7a9b6d2931bca05949b692c2a2c3010c8b0536d87a20f246758dad007645862149160a5274a4c1038ceaa5274a4c9b6536f87960eca949d28b1b5a05940f981fd040a35ec6b48d8f009e4dbc3cf87a7217a1f843f28dfd252609648c980cb1a314a4e9458dad0ba200b40b180af081e) (ReplayFast.packedGroup 6 0x170c9a440318b9e00c2665c46d263d014e029935a998f0cdc1494cc3866a4b2265fc3d924d52a3e01a92888def013c91d42ad81a60ab234fc6f70d3d04b609691ba89af0d4426b48b580ba4a6a42dc06d2695215e2e9929c909b1514972484986664bf2423c3d523a920a601b924a9033154c96a405b80b620a2408c35d241d20360b188188ef30cc487d47298afe108236ec33325f51b662b0931a87f30fe492446b780de470a359c04510b51a0e2c080b307d2430430286ec8b3b0d7411545158aea13f42cb44ef83be466a26bc569255910861b380c303110ffe19d92cc854b42a439687290a2a0a943e643f189ba433a1f4c58106d61ce21f3c10506c60ada1e0c66701650ece85a92c2872f019c8c3430f86be30c2176c02d0b8a43642f785c5235a00b4417882d21da450c1cb84e126a1079e0f38184849f0bb4175881082d300ac2e390d882cf155c20287e2816303c40798b108133176c36e40838b2a1d9a029c3d107ae3672019c06d237222d2018c28b038100be0f6869502ce339c0f6802f0bd200cc66f8031001201249b3919702ce339c0f6802f0b5616842e285c719b6333c11984270ca900c60198cdf005e16ac2d0816719ce07b48fc809900a60f149ad83cd0792109c6718d65198e195432883a126b200c4380847b19ea1e9414588490d6d014e017803319be014c2f480830fce0eca04cc5c50b8e3592041c02f0b5616840b38ce703da43b43d083f100621952029c05d00ae093c6694033805e0f04017860719de182c3078cd30b5616842f4816719ce07b401988b519c61104661824300aa076c3d690bd0f4220b401891350caa109c66d4033805e181c182860b19f2183c1858ccb058200cc2208cc28067334c1538cef061e0c140b280b50486095c8f5402f82ce339c0f6852b060a00cc67780b1078a00bc66d936507020f4c2208ce319861ea46658099199e06b401c83e707d2014c1e184c119f21cf46d6911519f9014e029816719ce17ac0f6816302d200240378cd3198e090c06881db0f5a1e842108031010637cc65f43e9813202c40b3802f26ca0fa4037820a87d3335c0178cdb0132333c058816726ca339c1e98ce30f520f14182830b0786130415d83e90f3e37e466343e982ce339c058802f19b60f4c6719365078a0f0c2608cf90f52332c15184a307ce11046618053006633bc0f690bd109a48042ce8cd30e4e43fc67e825d0e2216543b743e7805e336c04c8ccf007202c41e2816719ce4d942208cc307a6338c3d48ccb00a600cc67785eb19ea0f9c66b91170f3e42f4426920119a601bc8e184a3098233e434e920287cf33d40178cdb0132333c01c80b102ce339c9b2844119860f4c67187a91996014c2e2803319de17ac0f78cd30486076c3d687a110ad02660fc80b102ce00bc9b28ce719b60f4c67187a919961104661803319de0c3c182830b02ca335c0f48cd304ae0adc121921e805f02c41e2816719ce07b401785c71b82333a017c0b1078a07b42188cbf07ce33d4663802f0bba059c673803319de17ac0b18dc1084e333c9ac83a1074a338c00483cd19be0f0c25183e90c2a20bc3d0882315c2026464443e988f600cc677816719ce07b417e81630616059433c8cfd0e22195c01887a5101a4a84147837d0ede160c8c184ee87cf02c41e281ed086232fc2ee8391006633bc0b38ce705fa148c18585310d5a0f9c6b28045198e0a5c14584270742126c1f4867919fa165423343e982c635a21f3c0b103da059c6738dd926cd02c60198cef03da02c41198031199e1e840b38ce7105e3dd2058c03307d233bc34183ff02ca02c41f38cdb07de4b0a1f3c16719ce33d42e190ed05fa0c2c1f38ccf09ae0744355c1f90525135e01286aa816307b467783ff02ce339c34190ed07e219542d986570f4217ac0b181690e224d6467e8cdb0cf21acc6678cc7006e48f46f284d70db22b845c081c9013202c465f46d982c607445a88a8f0082026465f46b382ce339c2e28039072e070426bc47b09ad0fa60198cef02ce339c2f58ce30ef2059c6738ce303da00cc677868321da0fc432b87a1108e0ffc32a87010d6620b48a186d90e2233f433c85eb19b60fa46b28cc72276335c6fe8cdf07ba31ba6fec1ef24a2334a36cc16719ce33d42e18ce303da0fc42f58dfd19b61b641f4802510af07041458cc687d30fa46ec8cdf2442215c6658065198537f66718779a1c6331a36cccdb199e359442d83a904fa11ec35b43f1884e0fc2359cce302ce339c2f586b303d91a0e0b38ce70bd607b4417868319c61ace88f8cfd245244d467a8cdb0e22109c32b4683905e059c67385eb03da05949148cf5223e33f42ca91d90db24b0a1ffc1ed0b7e17742ef85db19b6333c67a83e780721de4663403382ce339c0f6862707ce33e42f683ff0d0637f467a85c30d3a186441790ed0f42211c018935319b600cc32b87010d66120c6634dfd83da176c38886530ca20864119840f084e333c8738cda916b130c99c46aba496331a341c1ed02ce339c31383e7087e0c2c2988cdf26b64d9c1e683890bba003c67185bd084e4d6435543ff82ce339c1f38cf90bda07b4313852b060a1ce4338823d04a2094c6698cc300aa076c3d687a100620ffc21f935326b50ffe45a934e87cf10fc1f343f199b600ce207842f1bca00cc65f403182ce)) (q (ReplayFast.packedGroup 6 0x44bc41e93010b3a32ac3a093d3178e2fbc5a793a515194f4e655835d06fe0cc418b912f107a167412e8b7b0e8208844058a7b17624e9697d8326844318f45dd86f515362e54049854d041a08843cc512fa6be20f68b9835d195620f43e28b4f17ee4e94897832906624ce412e82d91716202c5e347c585be1f12897ca11033a2a3241eccab22ca0cc499c825d05b244bc6588bb7064a30845bd880b8cc21bd431e820d03ae20f433f47998e824e8c405901a8443057c3cc822102dd4f461ae92729597036c56553cfa1ee2ce29e6c79b19054f2e0518172a7932e2c1628b94a78f0c7c86653c586320b1461190cd18214f0e18f870ca7834e5496041038182040c01151478c16451a9d7c20d06421dda9ccc3250e1d4b561068b7aa3ab15dc9cc50df86b20b641bf4c858cc219fa13fc63d065242ac13f85110e19202e86f8627275d09fe10683290de6202c3bb827f04452de65bc8c8516fa18fc6564b7996f218ec8ea4b79a5aa2de2928c57f02c6435c2af880d080a434c92853bf867a0c529dec4470e754d0622391e285e7007400b80c484db111c856424586d61bec0b290d7268243ba0e9c2f304da074c12253418c924d02955c34d25551b8e2be85bd0dc619b439e53ab8d5211d413d472f98a24eac610427984f20ae2146c26f05190aae1a8872f05554eee11586eaa773006c00680aaa25f44bc65853b79846213460a4acb81be2b2a9dac3251bb14ece2238180a76300ec05553af8b4219c29d6c5f1244d4eae1628bf4a4fb0d9493e4c558c0216f217ac75507810a062bf82f721690886142828105ea08823ccc3210f3130961a3835518a92eee6128b9506a22eea277c27709dd4ea6129826a84ab11c4237827a8117095404553a7a1ee2ee23eec34d0cc215a43ee47998f2a1e643e687b705e609fc11042a986a21b5415484d6a74b2fcc3a08bf8a7471d04330901ca74303f413d539f8baa1b1a9cec041051d4e0e6108cb30daa327a337c66f27051aae3558296a5374e5494d80aca737171c0e0539988a60ee423342278636089a9cbc62908a54e56009800901594e4e00f801101514e460e4828ea71f0ce436085590e454a8e8f18253016518263048c50a377105c95192ea990346ec640538d99fe19ec67652d58c823202203c58101861ca4337921525aa11548dc42138426027c203421b84361c229c5c5d90baa0a5287cc5b30b561bb21cdc39b21f14e26194863d10a246bc38453878bbe194a9c2c113021e008a9c1c4c708a5465e37e9196a19f010414a462da19e3142045c08b0c594dfe9bf8cb0a70315840b192ed2682189c059537f99661d1462850db8d42436c36252518afe4344928537d812e18fc2a192ba83a7074c15b537b8c7a19846fa5379851e178c149526b8afe49aa9bbc40b01594dd61948227235e1c3a9b9c09121d5089604b86410449331e66383012601204e2a580952575091e39f83c083af0d543dd824683ab075c0ea8812a6e30d7c9a7534da69a31429b7d1930012469a9b5c3550cc209229b3c35d21694d6e1ae935aa6cb182c3744c25869a0d54612535f8afe43029adc0b523954d661af923aa6a718343745351a1ce0c529a7c75d24754d369278cb2a697160486852c98bfa4b2295dc3550cc24aea9a1d1930012458a081c10324814d0637c83e9016616043029242a6730d741bf533395b6198453d408f8a4e027404753318182490298fc18500ca42d298dc33525fb02840b852fb90b24be685484d6a5cb14940c252e18a36147c22941cf866a073a96ec6c505214b562028452a59317fc39e52c1807602020e7c1cf0baa0a42942c5ff0dd1492e23c8536a3c3478492545638cc218ec43390cd0cfe158c174883d216a1eec94252498afe061492490b4a55b0184090529d86be0dfa94dc00d02414a4e2b48cd2a19f433c658528fa5c20482944d1590d69019e2c0836b00cd4a1605a8248a4fb1b9439e47b98cce1cf2152c2a50f7149ae180827324a3030485a524f8e9232aa925c6050de1492607e80c0a48743443b9523d860608ea91dc66723651dd63258774a44b017c0328156877705440c240eb82160eec26a40e78726105a000c0eb0002039a910c1b71ee919a633480b2a43f041c39447d586020a3a152c3930faa105a123c2a5048d45460819150844718f41068222837306e4105519f81fa4b3a060c0c1233d46ce2be873a817f13cc23691b2817702fc05d41cd839a0a5290cd1930012463a901c581218148062708c96a3f31b14149460998420b2451e40678c12019c92751bb9bb22dac84a91baa3d70c2417d8290817702ec01151e9830a434c09051dd934626942de51d58c7a2daa8e1c3ef08693dd61398022987f37cc61f46e38dc63dd28ddcc7725d62dc2263c6fb224e14dc30586a5098e1bb28cdc349068a2c3a8cbc275062946465db80b91671461e2d285a10dd937066e08296a2c3006c0905135905e1e840de511f8d4a16f288ac57d0e6d439e0458216a19f1d3c65550ad8b020dac39e50958a8a18f43864f758dc216f26d6c6411b5937f627f84989be70cdc87d4de58c7642b46ecc63b25f13706184823a9b5b025c1134d65866e05da67ac35525811a0e2ce868285db0f241764cef809e4d02673c3cf2685337e2e8919099b70f248ee40f980b203e2669c35525b90fc62b283f0999f) (ReplayFast.packedGroup 6 0x28fe2be836b215a08ac8608c23147d32160e4804699030e9400785bc98f708349ba4c7784e649e2627c5a1267d124624892b0988b2b5c0d08c48987706ac0d18aa2984b15f4856836b23720612611c5bb0b621bb260fc53f0a8214ec56846e18bba0e8218ec31d063e2b9213cc3650dc209e260ac6fb04e2497a602d18721e12a560d18a9497df0cd40218dc0977729ac51b84dd14652ee618482fb052d2c3e5878c48976b0f0c2d68478976321745934ba98a7e14f461d4b95866e058c86b8f7506292df62d685a10d892d1e0d881b7168d2dc659984dd165d2d1e2dd85a925b92cde19b81630b66439c8cb4b178a7e14f429d8c7a961f13746204afd8b0645da56dc52d08a52aa614986a115374de48fc4a6b89ca13ac6484a578026458251fc107249216e42d786ec947715ac07b817c945716e42d386ca8f6b4bbc3da8cd2940709bc9d7497f832e2c1a3c4c1630ac2490a0dcc97f214e06e21cbc35f0f8906e60dc86cf072e280c13581b90afa25fc3cd81b90e6e19743c44a03872e06e41af9318872f0e5c36781b88f93178c363439794060e5c17287c9136313bc62848fb8d421b1c2d091048fd7156c665439794061f244bf81b9136209ac3f59191072d1fae19d81c511f605c414a828f21f64c6c04e86a10d8a06dc13882730b42008c3768077021605521cbc1b912fe26c413583970fd606e44bf89b10c5a3bfc397836523650e5e4bf81b9136209ac1cb87eb8cba1e6c3c4c62d1956314465893c719050e5e0dc857d12fe280c4d8862d04d6049c39d8365072e1cbc7e9879b0882119c80283c500fe01748ad8e630fd603343c48ec300ea08c40158fac94071f248b949b186624a7241ec2d905be09ea179c2f3107a16f24d6c5bd002207424d2c2b3062925664bd926e91f723ec0cb89588cbf0dac0b186fb067e435c9c042b38566197a4d1c3e906624ce41b58581030a0ac48f180b302c61bec32f831504c6022a461c8c30342255a4bfc7c9055125ee00d80150189219e868911f0a6d20f68ae801f0189204e2be843f22651f260dc8799a3c61a0622380b28cbf034c0de463795be068462941bd8d4e09ea0dcccb30372429c0de81a115b90ec619183b0837b06f462843b18a8e4aa20dec1b9214e06f4154cadd04ff063459c41bd83720ccc0de824986ba0886172837e837b06e48539164837332c412490f7044232bc0dc8cab058606f40d0834b063e0dc43ec90ab1bb22b749e6826a837308840dc8c53032e2cec87b81b904421e6413f8caf177219841358c53032e2cec2bf90c103422b7c3cd833b135a26c415493c5107a2fda154d01d08ce111c03f92f2837306e4124c4ef037b088462841b9a1ee1e640de831f03420ec45dd81b904fe088465782a9049218dc19d865f219a3764330885910ca42a43c084d706e22ec49e4822b038a1f5232fd0fd067625ec4bf8ba918ee202c41e8be28c6f2b0499990cc855306f40d081b90f362b720dec799044232bc5ce8661037a30dc2a4863b219a4aec409832501222aa49898bd2837b08840dc879b15521e645ce8caf037a15341958661215d06f63cc8221173a06e410c827f195e18dc1548335038a09f42bf8661024e197c16887c90f4206f434084471f9d197e2bf865f0d031f5485a42a98f3208841d8827f180a2f4c1378b9d195e1a049909241188a03b439782a88d031cbc32fc44727450ec69af827e837326942778221195e1e6413f89a5134606e45ae8c05065218f432f8657186e025c9758de510b2218423390a90ff61df41e284d7082e1a041d88c450772419232fc7db24ee2d7431e81b90e5e28aa0dcc1b909df065c59c42258abe4f2a0ecc0ff09dd06e65ae832903b230dc9758de510c2184c0ef84670f6e01fc0dc822483b32c5c1ab8b5d0ada1f6c31e8a2b03be18f414d88670cbe08f40938a030c7a3fa416781d89457406c501c55f085e05ca3edc7db0342065c52b47db9552063458b45638fb6135a13fc22104fe314c0d38a3e84ff1e642b18221143628ec3cd8a2b22ee32bc87b863b0a92280c5dd866104fd158e3cc8221143628ec3cd8a2b22ee32bc1b190f722ee158c501cb9d034e280a2b1cc250ac528ae61b81a7145528ee1109177134b43dc4d1c22104d51e661108c4f0342065c56d8b370f32307c3de90f721fa325419d8cad134a268c6278caf176a202c5f9883da63649ac96f480b863e0b1442690c922891ef687b826a8f3308846278197166e069c9af8a3a84ff4aec866867f01920ba485b422184c60882124c741172a4b8c6084221907a0b946588b7d19561d041108aed031a0d5c2b68a6b06621de41bf8b7106b62d1c33080b919a621ac43790ab0f7e21341248b4f05d249dc8668c8084432df441e8cab04fe08843de835b26020dfc58383310f311ef619487410f7a1de45f78bc7172a305493b937d18211ef6194874115fa202c54d818d161d088613f8cab06521d045be825d177608843bc87bd17df202c5db47bd961e2e549db80b90f79088619487410442202c57e427f96fa20f41ac8e5126020cc413f8b070f330634546427f907a39441988cab0c7a1d045be825d15fa0d543cc827f107e321257ecafd031a29ea5bec83d05ca44bc41e835d26021674655837f062e0cc45f78b7d17ee2b7c6118ca102be4e9c9d2c20d0fb92fbe1ae837f0662)))) (q (q (q (ReplayFast.packedGroup 6 0x21a413e859b0a6a36ba2cdc12d0d6608c40668d0880b717b4268867304ca016c2cc861507ae0f442cd85c10b9a0a848eb87af102a1b5c39386890d3636ea344c6b304fa21a409a87e68b9b35cc6ba8dc51af9016e4168831106642f43e5878723ae352c02682a3026a0b3429a827d0d6635ca012c0fb09a20c3418382b7004a0994134805b1a9635fc151868926f2361202dc02500b617b402791d7224642f41e283d907ae0f4441686db0c2a16fc2e6827d10d204d43458d588b9b1bfc37e81b10d5e1acc4d686071b61009602d812d0b9a17046ab80251af917362f68615105a42f42e691d7109635fa2e6c5cd009e430a2e6cd4b0546309a02dc5ed0ce604b42e68d7d1a9635fc2e0884b0c3220b48a1805b0f55212e1e887ab887e35d22e6c673025a17b402787e5217a20b40128d591aae477c1e8843f1aa104b637f86f90b99009602787e5217a20b43d887870bda04d4434827d025a430c03a80cd23be16fc01281d1046608c4684412d826a21a413e804f0fca1ec43c38535078a0f641e886db0d5e10fc6d88ee5092634f40968e008d5f1b44294852f09b2367c772847b09261aba36dcdbf1b4e377430392dc89a307f40fd8ce919aa33342f884d10db61e14678860719c212ac9d346dba39e42f441687af102a016415085f103f6448c30a83c50b3617142e186db19ba33dc2548ee5092633923c2c6ff0df219cc33a8ced0b9b08cc9c344d1a39e42f441685f103f61bfc37e81b125ba33742e285cd0c2a33841c585bd0bbe33b433a843f19e103ee0fe830d060e0adc0fd86fd0df603ec268936519f513461c586ff0a661bf418985290a421bec0d884d11af2352c6c1804d026a182c8a392dd0de2178c6b984c11b0214d46bb8d290f09134602784d10c1637b46ae9259026a1ec43c385351b6a1eac1e283d91dca3784249884a8a6b0f5c7f344d1809e0e2c37f86fd0df606c496e85bd0b7e178c2688d370a6a1bc42608d4e8a6b14d46ae4d4f8dfa14a437d852f0dd2134a69bc4d10dfa1bec6a98ded1b5637ac09a86f1005a01d426087851bae34a6876884689a31bf437d84d11bda36ac37883d50982375a268c6fd0df60f641eb8db51b4e130437840fb83fa0c3418382b703f61bf437d84d125ba03ec9ba928525521bc495884a3274e1e4e1e883d71b3d03ee71986fd0df603ec3748cfa81f71e4c07d8d288f271bf437d86e91ab903ee14f813501f6209492c8dc281f71bf437d87af0f621e4c3c380fb00ea128c01686f11b6934a637e86fb25e513460fd8e3303fa0c3418382b70df617a42688d7919aa352c6ba8d8307a234a43c19143237e0ed2694c13507a201d40148d2c89a307ec71981fd09a218146f68cfb1aba373c1e89259026a1ec43c387ab80ea00a46a144d183f638cc0fe830d060e0adc37d86110f560a7c6668d5309a21baa3f3c13f1a5113466a883d10b4217a437e85290df214bc25184d1076a1f9c3f490ed106648a46ad86c5092611ec6a785c50fbd1eae2f481fd244e1ec43f49329094634dc6a887ab1a6534de1da93a707a2354c3d58d36a74f07ec66687ab19914cd62e09334a7470a849bc53819b760f2c67f53798df21bec6038c2b0e8a30b29baccfb1b9e0f2c6da528599aa35d41e58d72905735c46a68d891056366260ecc1d19ca36fc1e58da6983b307466e83cf1b3d30761e383d519c12f1637e86fb2509212e6a1812d1c0d1abe95886af1a9635d46968d81054612ac1448bc48d5f0a843578d5b1a5235442e182890d3a212c8f946afa4b21ebc40a86af095637340968d328d5f0a8437c87ab183a2f1436d86af1a814d5e0cb933f831a2ab23edca510fb54cce99983c9079a369a999cdbf07a6367a994c6fb0dd54bce3748d82a5c7182c26686f0905336044148d2ca5bb1bfc37e81b1071217942de52b18bde17c46ba52a99b8636ac1e58ce8a2ef0ccc8bb5279a4f20f241e68ec6a4f33b141e98ecc897b163c25e46b58bc242ca2e6c5c5079246b223ec47d0b9a1ad2937c4370fc5497e0c292c2a49f15d41ae8184a2171014885524ba496493c73e47c78f8e47ca927d02d07aa4162925d24b1d120f2c81c524b878e0f3c738524380be02028acd1590381070e01c81c2a43b1e5c0b751f9a372056a8c8c32d1f9e0dfa38ec3330e3945de3b1871ea167153c27890b2a2cb4ca432886ff24391dd619987610ee9458687b8a50a2b70b141b84489909a1ac4244435786ae05f2663c2e1198d37f62ad8dfc99cf1d2c9274a3b8056339a1a7c34f1475076616e81d885330b8c14c512f86624ce228ac54f0a2900c601a8030a23f130c8644b0d961a135c58f50f189260a4a867c57709a12b6e2928adaa19301b41e14c4b802600240544c438c1e16f259acc4309ba312a598cb3509ba2cc210ac2150c5d2fbe5f783a2a03b332c6e0ce671b8239fa7e9c5a107853f3e18082f705213eb600d800d01593dd62b087229997332c81783cb209d3b0e02180aa9ce7332c7338dc1879239ca665c3d107ae408a619c53d0a7630ca657d0cf231d31de2f091c488eb11d463b4c938daa31225b6cb6d15cd28e651c8a3509ca324a51cc4eb09ba28e2656c5410a7a14ec55e4bef808a2fba650c58322e532560cc8a3f8346296a139c273147d308e2d29356947f0c3413a924a856b15f41b58a3f0309079e30682b503cd) (ReplayFast.packedGroup 6 0xf5c2e2802d0dfe1bf437c85e305da17b430c882f105a20cc87690bd0f0e1f7c1ca91d708f6103c36681c9038a19646968d7d027e016c03a8d030096463c68942ed8bc60f5c2e286ff0a661bf418985290a4206c41ee838b0b7a451c2f4861910661e1c17643dd87ae171437e86f91aea4a6441790ed0fbe11ec36242ed9b06350c027813f0a69011637f8533062614a42908db51b3e00a61c59146804f072c17683dd07be0f4402880271aee34b4014922309a21e1c09688331f95009e2cd83d125ba01142e68029004e34d411884290bee463c6a18d110c0a427469e459b829604fc69a44d19aee35f40a585c121b10f7e17683dd07a201442f286fd0df20f7c268859b1b01134696e85e90ee248a21efc3dd05da4b742f281cb0dfa1be41ef86050b364b742f482ff061a1aac3598265046608c42e180270b9a049c26845cd87a247fa013c027005234022e1ce0120c634f2268c3d10b8635046fd83ef027e19d451343df85da0f741e892dd0bd2072c1ef84d11c0e170e929922889a3179437e86f90b350f7e1e8920887bb0bb42f281fb03961bf437c8cd507ba166c02e92dd0bca01140fd82ff061a33dc2e183ef1dca0e9423d8cc90d560a24359826504621e6c66083df241a33ea1efc60519e21e146b443dd83f64b7467283cd0bee33ec3028cf10f0a4952176d2dd0bd217941c481fb03961bfc29983130a520c1c29086fb061a06c41768cd519c206bc8a38607057233ec67882a10f0a0f741ef8ce509a204b4614894319da17043129335105e209c36983bd1831134696e85e903f6099434986b319da09f466493350286424441843df83f60bfc18683df19923b942498cf70d560a24359826517910f7696e860719e214a42f281b10712148437f85330626451c67d86fb221e33fa176c3dd05da371c1dac69502590bb61ee81cb05da17941c486ff0a660c4c29485210362451c1da8dc51afa13246ed804f07b2448a1dac5290bca06c41c485210dfe14cc189914705fe0c341ef8ee509261aac35982331afa0ed426443dd83960bb42f283890dfe14cc18982ff0a520c1c290830d036213448a382b907ba0f7c77284930d561acc132826317f6315c1628c2687bb4b7429485e503620e2429086ff0a660c4c8a385c10bd217341ee80cd2522340a2e6d2dd0bd2360c6f083d923be20cc3c38cbf1a8513462e081cb05da4b742f480251aea013c1ee8dcf09a220b441990bd0f0e489c14d85cd1b7e32fc69945cd8df6131437544d1a5ba17a42e083dd1b9e181499a8dc887bb20d48eb42eda5ba0e44339812d05da35d46e3804f0b8219d46e486051b9e430c1e283d91dca1b6c2498d3310723732176d2dd0bca0e2437f8533062614a429081b1228e181c1768e030cea1322176d2dd0c0e0e441768df51afe170402790c3078a0f6477286db092634f441c8e0085db17941c886750b9a475c94883dd0f6234247728787004e0bb46ed8493076b34ec41c8dfa85db0f6467741cb83f633646b881cb1b0e0bb46c492dd0c0e364c3008d8d09a24b743038d930c0236342f48dc5266a3642176c2ed03fa3632176c1cb1b0e4b740fd8cd91ae2013c1e891db0bd219cc0968d912466477a0e5cd71039636240fe8d8d0b8a07ec66c83cb0bf6013c91781fb19b20bb46c586f90df619cc0968d910cf6020c6cd41cb8dfe1bf40d8838b039636342ec8c54839735c401281fb19b20ed46cc85f907160f5c0e586071b26134491886730cea04b46c844d1905a42f437b84411a29072e2e285f903f633641c0804f035e1bfc37e86fb036216f42ef85e3039636446cb84d10d3a20bc4168827217a18940ed8d93047a185e3458670876b1bf437d81d1899a03ee30586e6804b07ec37e83070df60c3415b81fd004a33646b88d8d1a9a013c2f881d11b321a2430b8d8701f620cc1da87871b1214d430581370de213046c540fb8dfa1bec9188673025a432c07d8d90876b17c4027882d106642f48a1878723e60ed407985348c2f07ec66c81fd1b1a1a2402786ff0a660c4c294852103620e242f291471b1248cc96e86051b2614a40d883890a421bfc29983130bca451c6c4804503f633640fe8d8d0d121bf437c86171b2e1abc0e287c88c2f17c42e188430c2e362c33a93471b211abe359852903620e2429086ff0a660c4c2f291471b120bfc37c830d1a5e00a48a78d8b09262aa2344c3d707a2361c6c4860b25b907460fd802519b235c40278d4d03fa363417f830d239e1ec43c381d10d120f141ec83d71b16361c35990f11dc91a2669780292519134637e86f907ae333c3e48d9683a307f40128d8d1ae235348e790bd105a17c40fd8cd9046636440e883d11b1210fc99a8d9283a317046b88d4d239e42f441686d10be220ac30b843f01f719d46c9405b804e1704997402583fa07ec37f86fd036203ec36884d1004a35e46a9804f23ae04d43d687b10f0e1a246d58381005a01d4954838b10d209f435781d1038e016c2de41d18bf206bc98b81d11bd616fc2ef869d1bce209c312843f1bd11abe0208d05018e110468b468983fa35e409a86d125ba016c359827d10d1166e24986c480b707f41188d05018e345c22084470c21009607d830d060e0adc012805b025a166c6a58d7d054619d4613459b80b604b42f684d1009e475c3d890bd0f0e20b499a8d57026a)) (q (ReplayFast.packedGroup 6 0x41d214ec5e3137109062ba8536843b178c00883c50032172c04080b50db60e241c58dd508561aac038801f0bde0f246d28da1206219640628445088e43448198675125a1a347ea823f0482080c0fd8fef1f620874135895f04320a744a292b907ce119c17c8309085a08ea14ec5c1058a44d499a421da182098c4a2891b053a087c10e87cd0f1a033a346c5af0032430487f46598d560f241c48659088e40ca32cc23d08560e2435583c9206217bc2e586750c4a07c47ea805d0cc5178e22c867308561aac2e583890bc609940fd8659205e3b1c7d890310bde171c99581be8cb31aac1e48ed51f8241bc10f868c8bc7172c13291c688570f14369842b085e19622e2c51b02e910ae34a838d0f0a10ac1c786d30b9617143c98537088a178c76a80c91e291e4e1038dd68b8b1e1421586ab07160e241e492790b8a11140648f028f0b1b4c3b8c3c50cb31a5432c46db87160e249998dd68cb316d42d386510df21962369c5cb07160e241038dd48d57172c1c586ab0d5f07c47ed463588ce17e431a465988ce17e432c45eb8bd64cd2355c38b0b961b4c355838b0d263ee42e583c5003200440408207209e1b6c34d90588d570e2c3498fb91b7e36f42e583c50b6a16bc2d38019002216e435586af0102080c7fd8207209e1b6c82c85f908ce477422281a321a2157c46546db824e0dbc9368f5a8d5f0e2c2e586af0da7080c7fd46af87163c2c3498fb90b960f1400c8011040e02048278f5b22761e7c85e86ae8d9b42fc89d46ab87161aac2f1904e8d570e2c6df8dbd078a1b3422390530cea19e482890590bf2119c22286aa8d9b00441e280190b960e2c04082031ff60e2481186931f723c2c35787ad0f4237e47ad46af80aa049c2f8838b0d263ee42da85af03b61f9411e824320ae414c7ad867124da1cc41b790588d5710ac868469383f6172a346c4111229172e1c4838b0b96190c34c83890716172c2f1864399960f3c1ec83d52049172e32185cb0d2e1a4c35545cb8c86172c1c4838b183a492c35786cd0d261a3436946d78af214da369c38d071e26ac27184e9133a264c2ac90ef26060bf44b285370e9615e44e346cd8c861a64355469387160e2434986b3878e0f3473446af8b9626ac1c583892496190c4e087510e8625949ac89c68d570e2c1c48dc08d13120c14589328c87169c2d783c50c860e241c58e730c4639fa321c5a70b5e0f141c58643078e1a22321c38907160f142d785a71cca399c1e686231cd118d6008801f257e155405545cb8b9618d41e383cf07120f343218e688d273994347c3d31ce918d622f85cb07120e2c1e285af0b4e18d4732868987a6188c73a46598b6a169c34746358b960e241c583c50b5e169c1ec83d50c4640922e5c3890716307431a86590b961a22347d2bf0aa61942344c5f908ae0e2c008801f257e155405580cd1d99172e1c48011003e0f2c2e585510aaa02ac0668ec68cb30e2c1c48e731cfe190e1e285af0b4e117c311463587160e249ae8ce28c0f15c429b45f9871a0e3c2c685930a6d17161c485c48bef42fc88b45e98d2e188a2f1c3c50b5e169c31145df84e20cd496f45cd8a9a4b5c9b445cb8ae243422e2cda71b4643422e1c6fb0ae643422dfc16d027600022cfc5a10b56195223ec5cf0072456423e459b809a00ac09a80748b3315d42cb4535865218f429f870c89a34ae49dd4433850a00d40e08df90b9640949a2905a87bf2ccc26f8b2e87bb1264969849a834b23140d243b58aa645da1cac69b0ecd0bb633d921a855f1be437d869b1b51020e34d8082846306644f641f98dfa1bec30682af0dd107a6294830724bd020e37c86fb010507763c98ce1079233720e8c6f90df61d9a0e5c6250cea190a012c1e90049071e37f86fd0716310a096c4970d1d014637e86fb00a103ee37e86fb26c9014630584c10dcd009e2e283d70fbd00960fc81fd01f6009c0e580250dfe1bf437d81b103a24b746d5838100a20e2c2de85bf0bbe178c0e38de71bd604b426686e6825b35e40d783070df20c3415c8ded0bf20a848eb869d0f6630ac5ad86350b3d01460fe802703a24b746bc81fb1b864aa4028812c83a303ec01381fd1af21684096860b0c0a07440668d0483a337a46e181fb03a2345c84e83c5108a4aa20e8c23100820bfc2908175234d04b601381fd1af2072c183830d057237b4150812d04d24e8c34d8df0825b04b46f386f90df6309c6168c2b0c7a1d045ad8df104c61da209fd311186103ee01381fb03fa33a2028c5fb00ba1bf437d86e708661ba2022c6ff0dfa0e2c62a4027839600940fd8027008a335466e928119c2014402a84411989016e0208231231d01460fd928119c217c437e86fb00a220b485e87e5244e33ec14d92e280a307ec9408ce100da17142f8929719ca130c0288cfb218618541e28785245a33c2028c6fd0df603ea022c027008a014466d83d10bde012c02d859880970f440289232808b009c0e580250362012c6b98d9f009e17c402291d7217a20b421f8db1266a0ed46d7405ba3be19cc0968dae808b367c37e86fb1b6a0114266860b237216fc37883c505360772025c0250396012c02d83d70b8a07443c38833253204fa0e8c0250396012c02d813f009e051429a413f8dfa1bec6ba81d11b05016e1eb85c50bda1864417882d21da42f48eb88288097) (ReplayFast.packedGroup 6 0x4415a438f8042110a1c4c53f06134af429a424d938224ec3588992823b18fc67a40538a4205d2017c2ff02e9008602b859500ae163c12686dd0c620ccc12086f9248a015c2c590d1060a0dfc02b8021003200bc28084f507fa04741848d2710ed00be102801900224b0c0178153010100be1c58389005e014c6aa424d88be0932184c19d031a21ea126c38f248a069420e80570b5e169c00c80110b720c242c5824d0d8a13ec93f8081078a22e40ce888a878b0e2c1c481dd21a2014c6f7438f834a107402b85a70b7213f436283090ae20932184c9b90612270214ec94b138e1b544ce424d8906172a0d2c68b034906fe1c4838f0d250696126829d0b8610b421781a50be61e1437d83990ae60f142c78011003e02a40df43c58aa60f1417e90ee834b10b4126829d0e6a06942c889ab0f6606ac0d188b2834b1bec86881630da616540d2442f849a170c2da85a70d1a1b4c32a842d08ae16d42d386530caa10bc87081a48d1b16d42d387af0ca910b621685c3049a0a742da85a70f261a3436e84570ca91a3614e824d085a1f242e1879313560d7c2dc87ab109216041f481850d061a320dfc5b50b4e194c1c68389037d1e4e2da85a70ca64e4c37d838d07121e4c4d585730b1e06fe8688435037e07b23e4c24d085a1d7c4d593410f5506fe0df89bb124218fc4c4479383462342216c24d088e478c21646858352226a2e1c24d088e478c12685c3085b0e6421645f3a68209322e1c24d053a110c1318d190b1e170a221c8d1034626aa1e2c5530b8509362d785b50ce20a742d38443049a16542c7845721ee0f1437c90d105fa43bc342825b1a310f162c783c521a20bfc12e81751a0d0f162da85a70ca207b40b18d1904b606fc1e2424d9356110c2d785b50ce200842dc90f70f920d6c3d5879302c60cc42f993011ca2093413d910102e917ce4d587ab0be61d9a0eec1dd25511f262d785b50ce243dc3c2c78513551ece39a85f30edd0a762d785b5053a19c402b89ab21ee09743c2c1ab0f091ebe2ae8652853b015c4d5934105391eae0d1819911491e4e0cc81a910f51e160cc88ec8ee31fec41046d382ca1b4a36dc557093d1b4e37d934a8d570cfc36346938ab6127a2f4c32d0bd11a360108019056247da344c36b045519de6ec863b10c21fec20b46598eda06e231ac31f25b517e619290d5109917ce37c81630ac243422f4c27105a60a4a241c5e921a20e246dc838f1a8e127c24189928bd30c3417f8025052e00946b783891b760e3c6a4849f0d11178e1048df08b970e341c78e091c1614da2e4d1290b1117060d088d08483154c37c838d071e090223fc5992585111606480cb1c2d10ce70d80cd1d510f1646b818d120d0e660b185550b8509060b2824086131d044e341bf837e2604320891a837f18ec31e891480af116c4b9801900220f142e580810b96081c21983890716375402b81bf078e0f346d583990032007c131825d061215bc2ce90d1018a1554782939301923b22184c0570866267426f8309132510ce02b89ab09c6267402b8433135613b444d44338732015c2ce89ab09d2264c481877903222342216c9ab053b0664481421d86ba49c20dfc1bf040e172a0dfc1bf00ae172c1e2838b003200441c4829d204a0204093820303f608747d7926d1e990b3e14f82ce873306fc4b2429d8b960f1400c801101020e2c02b83d3053a1a4c7dd429d8716015c1e98399053a3ff21ccc1bf05ca259214ec0390ba2015c1c5829d0f4e1f842168399081e0e2c02b83d31b860e246ea83c50022007c3b8905b08223b3c05682650c6910b61e9847f1eb90a761c5805707a6172c2198f5c837f0a7434d829d07120e2c0df8dd5088a015c2e083cd1b5610b20dfc3c5037e0a722e0c29d0d3611141c4838b1b3a367c14e842d86da0f14216444580ae0f4c1e3829d06da172c1e2838b0712081c6ea8dc30d3610b62fc8467071a0e3c3b6876f0afa157429b429d8b96080c02b85cb07120a74103842d078e0f3481f442d87160e2481683d320bd10ae2ba83e78aaa165a184c389071e495a14ec0570b960dbc103821d871208741e383cd1fe108761c583891ffa0f4c7f640578b96081c02b41bf8b5e169c2f440578d56172c1c4821d0792015c0fd8fb080af015c10c842b07121aac10e83c9206206fc78186db071637542e58011071a0e3c00f821f24f207c40568fd5085a14dc22190330cea189412191f5107622d202bc6ab071206fc10e83c91e06015c2f78011078a00642e580810d263ec41f388230f3e450c1db879f217a1aac02b83890792172c251829d206e12ac7c6814d1fde1f9418443e7871200d47a7429d87120a74184c1f11fa90a763cf90bd0b5e16e492691f2843b06fc36d83890716375421586ab0b9616bc01080190b7240bc78a906f00ae172410181fb03e2401c7e08fdf007217ec10e91410f3e42f48a1928323e61f941db8f99053641d4251812523c61bc210ec389205e00e42e48011071a0e3c00f8219043e3b54056840f085a14dc2219071048622d43d690ed0f420e640e0911708f609f45159072837f08740df844720e106fe1c4821d085641bc2f185cb0db60e2c6ea86ab078a16bc2dc85f3053a19dc83b820303f607c42fc90071f823f7c233805d088a43442168ed5037e1e7c85e914323e61f941db829b23de))) (q (q (ReplayFast.packedGroup 6 0x382a028c529060e014422083b280a336ec003804d1be20f5c1018cfe809b08140034049809236ec0138e11000e01346f8805107aa082467f40518022009c7088049009a37c430086ff0dfa01444b785bc80a336ec26d85210a5e17540968e0a809b36ec2f690e31a91012601380490c1e18046f8804d00da014401380490c1e18040268d8500ca016467f4051800e0f640288cfe809b38446c284db0a520c1c186852f1abe134c1608d8e8093136c0138e11004a35bc294852f009237c42e3804d269220b485e806f1abe134c8e786b71b0901be0138049009a001c02c8cff00ca07bc6c24065804a35bc7088df10b8e4d2401588330f0e013c488405980da001c028c03f029a0202026c0271c2201246f885ed000e0f6467f843f268a11047028dff1a4a4cd40fa882d1b0a42f4121805503b5012600886ff0dfa175c640845907c1009e29483072372497c00880271be201446f1860b0dfe1bf40248cff07aa36ec2eb812308b23202024c0070bc6009e8dc8d5f000e01446f1802719fe07d46c285f100b201241e98dbb087e4d142208e051bfe349431286750486198a024d1b903d1009e8dc8d5f000e01446f180251ade00ac026813707b201d43c190bd03f203ec6c2829b2759001e6cd842f19fe001c0138df100de012401280651add01be70880271be2001c2178cff1b3600946b7806f01ea374c08c81b3016e071c4278de30bb6094412f83d91bfe381433a8c6e8233009410540f58b8e00ac1e88169235a303c163927a816f06cc03780271be2001c2178cff1b36183c0e3911f0bc2357c6dd82a307ae303a037c0271be2001c6cd80251ade10bc67f82ff061a382c148828717c22f2c1e883d90546082c6e98de30b22357a013cd9b004a35bc2178cff05fe0c340138de3029601bc70880b71c160a44143869d17c224dc434847d079e36146dd8dd30bae071a05bc01100de38442178cff1b36009c6f1814b004a35bc01586ff0dfa175405b85bd008a180c6e993371b0902de0378e11085e33fc6cd80271bc6052c0128d6f036636142d3886880df001c5e24027800e009c5e28e10804f00446cd85b9000e10bc01286ff0dfa0bfc18685b505222f845e5893705420a8c6c28d5f0c06447c2de8dd30bae4e02003c42f19fe001c6f88027036601bc6e981c7004a35bc6cd802b053602dc80c8e0b0bc236ec1eb86b70a520c1c890925e816f009c0378dd30c1e10bc67f8d9b026a052c6af911f1bc5001e01381b300de374c0e3860f000e366c0128d6f085e33fc0158307061a17542eb8e0b1b76445c3d387e1108e378c24a911f057501be013806f03e637c2037c0251ade10bc67f8d9b00cb05140b440278536366c0128d6f085e33fc01583070df60c346c282b9056e46e46e991f30f5a1ec43d08787222e28ec7058de30b5e13140e0920b0b8e37c2003cd9b004a35bc2178cff00560c1c37d830d000e0a6c01380651b0a0adc08c806d1ba647cc3d687a1222e382c90585af273637c2032c1e1000d009e183830d057201ac15d40079b3610bc67f86ff0dfa14a4297800700de01ac6e98d5f004e384426c82a30956302c0f2938107a245742eb8df0804f1bf437d9352800f001c7088027009303ec6e94027800e38446c28d9b0dfe1bec2fd80270f6222d4941823d1abe019469282431c0a181430b40279b0a17ec0038e111b3600946b7842f19fe00ac37e86fb0f0e1f8451d8de3004e382c88b879f217a22d49418d5f00ca131469286f10486181470240278df21bec86d91b7178a11ec6dd80271be1001e6c280491b3600946b7842f19fe00ac15087e50f5a1ec43d087e9222e382c003806d1ba602dc25040079b3600946b7842f19fe00ac6c280490fca1eb43d091171c161ec43f487870542357c2cd80b71ba60efc00340b799fe21549c091b71bc5001e6af8d85009200946b7802b035a0c44294830700d234940c4843f1c0a095c121892715ee2e4c07a80b7000d16d601286fd05fe1be418685b48b7300946b786fd0df209f4143939f1c1516d6147939e8b5f00946b785a7850a35222c8c60f223d10be6cd80251ade169c0f88d85040e37c42f8842f1bc60f341e98dd31b7610fc9a28e051bfe164499a442f885e081c6f881f11b0a169c6cd80251ade0c1c1868d4922761e7c85e92591abe053c943800d007e36ec1e48dd307da130c15c8120885f081c6f881f11b0a366c0128d6f00c601846e98d5f104a10bc3d645a78b4e07c46c245a78b4e081c6f845a79b3600946b785c70be218642c8c82f085f1e8489d8d4887331684373429da1a6093617b8174848311b42788496837f3cb471181291c69015e00691bc802300442d785b90b22058c0df85a700ae13dc1cc8555261a28ac373842f257215d4120829d21a20934703442f885e065c48145a7935606ac21745918b8210ba241c4f9099d110e40187f8837f37cc2d385b921f61aac0df4011802225940d3889a885f00444b2442d8ae61cda1e2c3650e750e3e1dd9338871b160415a402186b200821c5c56719a50ad63ac9132834b1d0c975402185a64422008c02113560044342401f855a0c5200cc2e1052900462da85af0b4e16e412e838f0662006400882f3034a0e2c970817480330e3c853833104ba0b9401081a5071600641c6801f02ea146c1348453018a1d9c8974011834a) (ReplayFast.packedGroup 6 0x16ec363909721f61642007c0a90a4e0bcc007801712c21d3c26c85a90b6e194c2dd8197034e0fac36390970b2223fc28a8896802f02a400b826a801f02a4293800f0edd005e87b85f2801f247417991ed0b5202a4179835b0b76149c0da801d04d642e400b800f0ed21bec0a586c70ae618f439f85b70ca6024422285a90b7606d400e8017001e1bec0a586c7032e069c47f8897216a4304129847d2159111618f81b11f921c247b98197044e185c2cd82852182238a1adc0a912c10bce054826b21ee1222054c52705e60dec1ad85a70f320cbc007801d066202a433185a90b6e194c25084450371128622b84a109b23b9a222c5b70b6219c42d48653088a424c0d185ec8b4f43dc1adc2f306621e22179c5270b6e16c42d4879306b60bcc12e86450d1a435c338800704c6194c2d388e112124dec46e45a78a52148400790b508aa463c0ba84a11a1218f42d3464585e6059447f42f384ba0bca26cc63d12390bce0bc835b0f2616dc2d885a90b760bcc32280b903321e9c26c875f1a461a3226cc5b70b6219c405c818d09b2435c0b185ed1a351e9e05c85bb0b5216dc0bc85b105e633ac34690d70ce226cc3308d1c8c8b19140cc892a8c8b0634455816321ae136622d800686b71e4c1ba835f06ba0d6c32281b903322424470861904c61362322c5bb0b5216dc1ae85b106b60bcc1af864506ea1e4c29382630ca61e9c48488e111ba198431e90928f4f003c00e87a7121a18f479180c908ae02b477347a781723c9c79186610c7a248a3c9c74113861a342da81630f1323fc0c688cc87d70cdc1f593128f0f157439145c58b8a061204cc6910e22026230ac5ef0c291e16237910a8f0719048dd442382c615e423684230fd51ace19f8f74874f0e941d38425884a107c24585368ba300340048120839713740e541e18b0207821dfc3cf0d650e2e3a3838a83ef1d541df41b7836e07da0e3c4f1038d09062a78240838717440e143578ada0d5a3b9c02519a114d60128d6e83ab1d3429a41af835e07523add31f23d10bbe37c878883a70bbc0e941d78dea075a39ac32127491cce52b929a8dc71b845f74273861609ca096c36502591b4e1948dac84470ca41114245867a091235cc2e3272104560db81148d5715e4353c33306be0a9e3ac82a705691a360da81b70df60d7c18a46858df24efa335c74f12c1198e3a089c28c8b16dc2d8835f13c918be318876d25d9189646181ab263918662b38cf48b97065c47f4527a14e149a250c5cb0941185e4a382c5126d183e24591548c17256c494866112d1149e46681a1031a258447f81650df2149a2f9c5f311d206ac47b45f38332065c4ab45ed9156231c33088d88bc70cd414745cb8126025448945c3834223322e0c75b078116f636891b48b6b05942da45b981da12ba2dac6fb06d6435a23ec5b10b761bb43748733017e11f42c845af8e82334a2d3c63b122511160d184448b2326f42c889368b3706c409d887f050a0a247e445918d62263a293c35d0666435a287c13b1c410bc6178813d028e052471142f185e2396c09d8e2885e3051409c8f46826704cc178812f02723cca178c1331c5204a471d4133827a051c0998e20844f218443287b70f02089c17883708913122447481a11141136631e88dc888b234c31e88a68867111421944d3887e1352250c8a7012e22ea244c197031a22ba23ec1630df20cfc86b442f850a1f1a1f5c00f003a02a493a80ac87c30bdc15b43bf8c8a0efc39d851b0a4e43bc17d862e877f0bdc18190ef0a3e18ba1d9c6b31cc902ae009800901550c361ae8575263e493c40881650df20ccc36e876306fe092c00f429384e20b5c14942c186ce483a157c58106d6478c060840521a50a9e0418738854715cc3af835f0e71097e1c9841284a3155497f41f98cda19ac03a41f78bfe1a9c03a407980fa01e401141e9a16a0bdc0bb41e58aa64c2a041c60521de189c04141e18df60dac86941cb88d2159425741c78ade48e20d6c6ed182a1b9a0b4c5e10e4500460089220829700445ca413780224e12081c011020504d60089150825b0044371412380224cc208cc01124910456008926a8183004406040bb802202ea07dc011022903d600886b8816f0044287408380221dca03ac0110b79008e008802280df1d9c0dc4027a18a285c0ce8aa2800f001c041802680b315142444051807e0e8a013c0070d36009c02c805080cb196c8d1849880b30c3401286fd05fe1be414791a1004a0c3417f828f0a421be429784990cb50146013830d0df61be429080070096009417f82910ed230045ff8bfb04ba098c0ba8b8d16a62a443308840809b01340288b4d0c762d42028c6410c7a2f92026cbe916aa18fc5fe404b804a012c6b18d6d051234aa025d14d050e0a2c69740498852463a013c2af000f001c0268df0800f009c6e9800719fe0f440128d6f0b8e012c8d640078406001a013c011004e384400386ff0dfa0c1c18680491bc6014402c8df10c020fac2eb8d5f03ee45742de8d490412361416091b1001e33fc15383a7025613cc441405980a200946b785c71a9201643d0882f0f4620dc0138e11087e3814037842900ca343a037c5ed004a35bc2e386ff0df2185499a867324b637fa032c0251ade171c20784271bfe087c0e54059804a35bc01a86fd0df20704018827d2342)) (q (ReplayFast.packedGroup 6 0x23c447e863b0826110c3fa86b1100e2394259930901e621e225ac0210be61ee42a6835d096a172c22b9301131624fc04a87cf254a0ec225ac7b908ff113c408418b80421ee4480881103162534227c4470839062e01087b9257219142e540218f7215341c083870dea18942b4844f02be151c2b687ff0042062c26f85b50d1a121c24280ed0daa038c356924f11ce17a4472418b8ad21bd429388090f72153422d88ef249e03b42da84b509c2250495c88888043116c0bc92c3089e18942b486f50a9a151c0af818b0ada1ffc3f6816b0f720e041c3838309be0f6c2da868d090e01c407680f70da2038c010815505c224e2227c4570a8611fc2d4844f0f5e22f2227c5430c4a15a43dc844f02c21c243fa8807255e1ee42a6845b070e0e0c45b88a309be16e492747098f720e041c28413082a18ec384444f8a8618942b486f50f720e041c2856d089e1fd420984150e1319040488f7b1192099c45445a98b521ee223fc6250be6153422d85530e12136c26f847e8e131ee41da86ad0dba18c42b4854d07020e1c1c18385090a1ffc40288070ada1fec2578161082603b492788f08a8715342a187228be7105c4cd87af119e17cc2b486f50f721d943b1873f0a9a057c2a3856d0a4e216443589bf136e16bc193892f04b6247a2f9c5f30f7100863dc854d10ea2214071802111011a9e37986d10d19189620b899a8adb0e1c1c286f50ad2203a2a6c62512c615b49578991138a153c20b8573016e0a8c3af86d10b2e136c27e86450d4e05844488875113a15ac2a686f30d191a9e0c98645883a1914480468d870e0e0c3534645888e20422f9c75f138917b63bc89908adb15b42f687b88b7715c43d9456d8c8a1ee42f98725132215b42a784fd257e057c37a8387070a1cfc3b18765137e153419587d110c6115c2dd46458be61ee420b924f257203b44c8899b129214542b484b50e7e1dec43684d68be71ee40af86f5082e116c4b8899b11321c242b4818b1202493c18680ed137e153430545b58dea15a4305441788ae261432287b90b6a13dc27884db07020e142f9888f0d1a1fbc3fb87cf117e3dec0488415082e152431886dd13291f3e1c08385012a152c20a45f38f7216d427b84db0a861f7c40292af119e17cc3e747df8c8a1ee42da84f709b60e041c287f30ff61a3420a8091012a3dec43a47cf8a8e1ee42da84f709b60e041c38487090a037435683b511391f2614e936d0e351ec621d8536889f0e041c383850a92113a2dac5b50f5f4abc3dc456d8ada24022e6c381070a152496b92ea8b6b18944b187b10ade115c3d988cf033a063422f87af0b6a22742ce89048b6b1d042da85cd0b3a22323d8c6250f921f3c46d87b1031a167448547cf883a111c8f188cf031a24023e4c8b112d606740c688870d1223aa3dcc62512c51ece2a987630b2d113e31d844e8f63172c46d47af833a063444a859d11f9182e1c383830c151eae964862288a3478c2288c248f4f001c29b4793844a1e261b581188c4b1894391c45713091c264cd84e711311b1e1c08387109a1ac48a546ab89be266a353c52721091a361c0838300e60f6a312c45f0c4a26da335d0a7137d198e1d183a100123f4a329c03f00c60202221c381070e0e142a184df0826110c24246258342233c0f28625137d191622d89708b6b0e041c288f10b6a228a313c33b02e9189618f85490e9e0e041c2863b25ae376230bc51d219d182e2938809095d106e975864110c21fec20d45f38a9a0e041c3848701ba22622f6d2af119d17361c083850b69172e0ce889e896b0e1c1c186d5096915b62b689c48b87027c0518063004516ee4db8dd9130916de31d93688b6b18ec2e645b18ebe165a0cac56b032a058429386f312ce062c2d4d2af11a9146695985188b4f1ab41da459b8afa1ee22c8d37f0b221d443a58cbc8b234dfc62d874318b9149e1c283870f9d0b1e29382c705922f5a293ca13058a287a26cc5530e4512865fa8c970d6232c2213c13703090a7621386e0805f15fc202855f018200bc14e430f98620c3c9a7400f86be0ccc2ae800e891312a42528f8082ef0cec0bb447d9f023e1c2528f82888b111423e89d301c6289223ec0db01be2ad2222ca87141e03745ee43eb8c4e4e5a153c03b07fe458a0e0c28b25120702007c00f054d0d6e00786a68673003c3554079801e01e20fcc00f03f10abe00782ae8107003c0414045801e0112179c00f10cd0bbe00782ee8053003c0144137801e04da081c00f020504d60078134825b003c0964123801e048a08cc00f0231030600780c08177003c05d40fb801e03ea07ac00f01e902de00780b680eb003c03a4023801e008a129c17102e60bdc0e1c51b030906d61aa90ba83671a6c1e041b186721b2a0a5c20d26d502a6182852b0e75007631e90ae801f0074134800e809f14fc95e884c803b00744d381ab12c1007622f800f936a003c29389bc802f455429b400f802e003c054852706b60684466833b0b9616d43b44017815219ac00b86250b8622bc195848921ee013c32e801c809f02cc305801da19a115c4a840178a4e02a4007866b043216dc2d481b503620cec3cd8651047616a42db865112c20c7c04881b30362005c13e8df3168e080c4c1863b1bca19dc7e68fe91d3200e40e181a7009e0f5c8864017802e18ec4c140178b52) (ReplayFast.packedGroup 6 0x4abc62442138176084a1cdc39b193d06b68cb81ac873706a451b438f90ba2dda1c3c74319510e163a68ca281df03bc60d438186d61be40b28333071a1d64341808b23fa0fa2160c3670582061407e80ba86b74c6c98980850269070e98d90c72626147404e813503860c0406b8102861b15d41ae83330ec60c341c787b283ef027c09a40f18bc20e82010c021034603c207ac55901ea1c6a034c66503ed008601080691351072e2be81ca85d712a481541898af603ec0c44069919e01a433542bb82164384051c09f0146008a041c7310105093e2ea85d30d65060687d82f7045501a6034818108861de420d8898830301a40c0824f03560d6a127c5870b0a14fc3798381070e0e1415d84130c7612bc127880f0fea105404884ac849f093c2c28587095e0aec207816109ca14644e2816109ca0ea41cd8043013a0bac20b88f285d714fc2c382eb0e161ab43808021109a120449c80191a8a149e34d876e8a33245c49288df09ba1a2448c44e5a1fa1de40d5890e849f16142c384af0a7e104c31d86f309b60e041c3838509ca024420a87f50ff6203c127870b0d5a43cc1c08db71a62120434d898c89cb16142c384af0a7e104c31d82bb095b4c4c2569207122e26341338518895f14fc15d86f307020e1c1c2885910c2203c3fd841501220e6c24389248737481c0b0839b090e237a1cdc36b04560e6a243c33b02e10d6e4b1926113090606034818106b50e6e4cd84dd13210d6e4cd835b09ba1d0c2f681ab12aa254c87e82bb121d0d6e0d581990c3a0e6c475877906b50e6e4cd84e509c613740d5839b111e1de4443439b813e028c26d813513221de487d894f05ee4b941cd441387020e1c1c284130ff62184127870c86b723d426e88f283030d6c3a185670a7e1bcc0b18387070a121c3bc90fb21fa481c05f82f7062e0bfc04886ad04561c2c42c880f02c2059c0c0448786b601a426d899109d2121c2ce810704560d0c2578527077206ac4a745278e86159c26a86d10e5621ac855884d035624c225ac08502ae489401d8022895f4c84083931308ea055c042807912e112b64268938883713ac4c843db841a06d215dc6410b9906562de872a80d301a4467819501e2106c4cd81a905760f6c0cc887887b70aec3a185670af606ac443835d043a1de40c2888f022212b44409277111a1c841ed42bb8e86159c0cc89010b3a08ac17b90fb035614fc1c0838512aa12b4498931324ee024415d8952883719ac467419580d206521c1c09125e104ae2b0812a832b266c4e280f1033203c40ca838287b721f498d80c08707258c480859d06b706a444c41cb8e721cf4333876e832b00840d58197034e265c47c8689112504ae2be835a80d3233c0958069214e106c0e580f10aca06541c083850356254c1c1816107b61624390881d121e1fdc19d930708290f6e475873f0e861d344b583c112b90e0e2b286f30a4e1a3440e86d10b12066425a41cb81e24bc43bc841b032a1bcc1ed8195130a159497880910de60e041c38383070a10543fa87f90fee201c4078803103a072c0b084850b1203b435686b10e7e062c66388e487b715940488381070e0e0c1c28977082a1fd4403880f095e058407683da8a3306ac4aa44b58e7e1d443a188eb07d225aa243c1991201106e4c38021135e106c9788542883700844d7853d0aca0e041c38383070a024420a87f5100e12bc07681ab0332259c0c58904832b008429f854912f906061c0838511d6237c4788751083501a609590a701e206640ca877901e201a40d588ea80d31de40108381070643ec112920705f20bdc04f919f026a008c8f3818100d21dac2c884292059065607884b5032a23cc11281ab09c225520cac0f1096a14642af9277044a06ac2a3853f0aca128c1c0838707060c9424386b1090a200c42f870f0c62196c6ef8dcb1b6610a420f91c3032a342c0668cf28a8f24c427088e48a33241428c85438356259a28cc22509c30d7408c44b5833203c2259c36701760602256c5450d8d121e3798381070e0e142a286b10a31110e0d58962882f04d48f3412b825622621edc18b11e50aee2c487710829003e2c0800e854747ec060419580c63f4c8a4418b86ba070c922412b835203c2079c77b103e1622078c9a900431ee420b80f100424abc460402181e200843dc80f3255e236a079c7b9255e1ee407982a30da202dc078854d08b60e041c38383070a22dc46a854508ae4dc445e88c90c76104c22187f50ff21ac440387f1100622b425983db090e4c24095887481e703c401085f30a9a116c26d80f309be25d412888b681e703c401085f3082e268412888c081e3153420b845b01e225b435580f1082e1ee401089a1016e267c2a685470be60e041c3838508ae4dc44bc89990c76104c3fc8397100624d4071848681e30084079856b0316065425682bb01e2227a15dc7b9004203cc0c581950ad612b407b894d06b203b42a6854702be17cc16d8e51260a0be44e486a7057512b62a6854702be1ee41c08387070612bc30588090de620044e485a7090906562b5854d0a8e057c3dc8381070e0e0c05b82a30da212b434688090de620040ca889d090e4c24071893c8317153422d84df12e103ce22d80f3096a23ba079c54d0a8e00843dc8381070e0e0c1c284df031612d448580b705462414368845726e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28144fd89f10e8e0d440d189cf0662429c3bc8175141214740d2872110b2136c27590a90329052e0cc81a913c104763e8918d0fde06a408e90a7043a17a405a814b149601e4418414ba14e01e441b838b10de1efc0a582e913ed20de521885d13e504760d48a4903521f443f8856703521f4403c8839023a160c8c447ef83521fbc3e881a90fe2159c03c8837023a068c4eb47ef834627723f4c74715c11f463f787d1214e1fa23e8c7ef231a01e43f481a914121f4450589f10ace1c843bc845d09d51fa60d487e8907306644ef47ef8fde429c8be48378346273241ad0a722591fbe03c81a90fde20ce523885d13e920c642e89f89057068c4ed48298c7e4ad2413c6411975207e65c874d197920563a38743196d20161aa86f514051ffe04b809514dd0ce62b083388f9f4dc45a147af8c7618fc4fb44ed8c7618fc57944eb8f9e13b42758ba48f0b02d49b345fb812a025c53044bb897617ea174c74105d10a9e15391c688471bec21146538e9e1ffa15dc2e102b1040608082ba8c5b1bf43c246198e8e186228cc7af0c590f8e339851886370f8c32942278636089a074c03501d10bbe19f82ee86930d1c1a48afe8fff18ec9e147f998124bac5ab47f581ba2f3a3f9c63f0cfd03ee07d8184881b2e0c31d8b88842b103410a47f194921d1c52047ef948e1d0c52447ed967a1d1c5a147e98346273a2fdc4b9057a4eaa1dbc5fb076d1b96520874d148d1b5e37d86d689a7043426945778af249f224cc03f0931134e2bb927d0dca134a032c06509351f9e2bb8185022203023f0cebd018e3bea3efc5a124cd1ee629887b88a7b14fc29e8a2e8fa3282c3a18a088f9f280427489fe8f7314bc9d583148f5f1ebc3a98751196d1ebe62b874d18b51e4e62e874718ad029619a80a48e1f1c3c1f446e3874217843714771868a0d1c5cb472d8dca0af2332c66516811c8e61c809515591c3e26291e68e130e7420046d3807e484a363c0b306d64eca359c3d120ed1aae853876e858f1aac1638c068ccb199459746ab858e28541658bca859330ac1648a468d4f2f5c62d86b118811a963f592d3017d1a3634a84668cd70a1c7e246458216191223fc09d08fd172e011810b259501e60cc81a30b9601e452d4625872219da03cc07904ba1892332c6b116151916080802280f3172c312807904ce0664853841996821d3459e43b996861d0c5a043838202056203cc6250b96160c03c917326361e6c2c182e108ea4c4c04e80eb04ce119a03cc5cb0b0645cc853807881d713e432240798332172c5a081990f36172c59386250ef206642e58b2f0332172c585862504ce1e6c3bc8b170332172c192884d10c21fec59e90cd1bca197430980790a260e0c20c40798b9618940cc879b0ef22c5c0758267167a213443187fd10c21fec1928579009e44e426d92c307724bc4048809d0cee10641c884030802114c4bd807881d706642e58b4103321e6c2e58b270332172c2f980eb15fd17ce0cc8b4281d718943bc81990b962cbc0cc85cb1616172c2b385f3009e136c0754645804601e498740eb8aee06643cd85cb0b06159c2d3835516122134027885909d242a4961872b0e5a0ee4368865d240a133c07591d50a3a464c0bb4625833206ac2e58b1a8c1706640d58b1a8be7159c02784e926a917a62f48a450e9a292a2f4c7430e8e290a2e5c5cb0bd213962bd835d030a044410e84e5018117b63588a328bd346342e58543020708ac1809321020e02f496381028b9b08ac1808107233e048a2e5d16b0b3a45f22e2c56d035e1d8c2a680bb193d16f65dd8c9e8adb31142a6d0a7035d12b600a83c288ff028401144138d4a035423c439b8c9a192403a4029a30e43e401440bb83462b5a047c36704220cec2a1838f096602ec09a808f21690e3e07e85c4835f06bc65341f780c204920d7c1af08fe0e6a0d7d0f703ee115c0d741d78cc208340eb8858835f0e6c209847f03ee0e3c3b2839b02d606bc1ae82670a2a4c04057854d0ada196c34a8ee316ee190463f44138736104c23fc18d1665104e65181f7071e204405a847f082632a463f82e917650e6e0fb838f255e2b5a1c7cc49071e43dc256438f87360e3a256c19716650e6e22f81f6871f3114256838f0736311c3a08c4c871f07dc2de8457071d16f61ff81f6895b16f42568c488b7b06bc2de8c49032e2ccc3c9838e8b7b150c62481970f122cca0fbcc9f03322ccc2de836d21ee07da2decc9f035631222dcc36b0232150e19d92fc83ef31240fb8c9e864f0c9c1c2d1af10a107de0d18ad703322ccc0cc8543035e0e140fb81e9071d0e160d783850ece16d6172912e870b0d742c091e7263e03f41c285a9814643aa1c2c385071f2ecc1c78c7e8a87150c59945a78e8618ec30c42af8abe1bec1574585813a1474081813501ad15b65f886b119210e1e97b853683ef4dc41c341e98afe08942af802f248207dc0f4454d8a9a025c04a8a688a9b2da40498abe8a870d742a181ae8a8f0d742a1c4e50231146639f874d0371139605092f0835f06bc51b44af8dfa4462256c74f19450e6e3a2874f194906be0d3839a804300840d7439b946e0e6c25644198c761062256c19d15ad110e2a286b127310ba633082e78c76433433f82e905ce42da20dc20d0da5105619490948827328c3a08ca8881f41ec8f6439b8736) (ReplayFast.packedGroup 6 0x20d2347c68f186910362068b6e90e343dc58d486f872a2b5a434cb7709ba2dca433c04325a51d3698992771f5a4e54092468f987a135c60146438a7e14ec51a43bf95c21d3457243b3a03a0ecc32183bf0d1d1fe6846905f09563e7a01ec03d052d1ef681b84ab1f1917262b285c925251d4637d857d24211d0e0fd92688ddf2cf43a98b1a8d37429c51f4385802232820eac20d070a07522f4cb1b0ea22d020cdc5e9167a066c62b45e98ea616e60cc8b1a8b6b19841ed45478a8214ec56642b58022066457f427595fe066c5cf42678a8214ec53c41c38b92135a008c1ab0022099c5c682b5173e151c0e182748a8f068c2a386ef14fd151e1ae82e1065a059437d920323c6007c4248067062a29fc6f993130b9e016c8e391c52716082a1c5c4d717210ad693b8275834629fa133c011056908ce5e086d5172d067e2f48be6802308cc03c819f002206ac0b2838b0e7e099c37d836b01660fa4302869b04ea0cbc90191e7220a0acc3a18315045e1c745ff42678d8a099c5eb438b8466067c008838b0b721ef21c5c0110f7a067c11981ab002201e42a38bdb17a24c941c581a315090f8e36a8bca87171e6c87e8c3321fa2f3c26e858926be206c97c8bc28467067c00887f904661ef439f81ab0b0616d45ea83e3214e2f62119c0110f7a1fe4008838b26e2429c11947f980221fe43de4853a30e42b23fcc7f90b020dac37d819f002206ac0b290a72182478c8f380fd10a60cc400f8315037a09b2429cbd9169621740f48bcc8ff30e2c34d87f900221ef2406c6a904f51fe60cf85830b6a429c3b3469b80221a6c3dec1a315211d762d090fe8d370e2c0cf82e50d3644ba3a3c09501262d323a1c58307c62fea157c331101a0aba362cc010e8e2fea1c5c01104eb06ac5eb423398021d0c5ff419f802206a4509402f8afe0cc4406802f26cd022e14a8047092631da00fd1e30b020dac873808b214642b2008c01f04c6007c0d5819f002106ce1718232833f070c8b4401f833e00442c0836b003e0cb4170920326020e04033875d09c2072403d86b90532082c0ae827525924e2c93f84ff0d89007e0cf80110356007c0d185830d122ab42c0836b214e0cdc86087bc803f06cc0cf4011a31a098c0cf918d003e45f48f180bd06d60cb437d885124a2219c1698010855b31242718c30833f067c0d581a3055a1bbc1c58ae684671b049c7823305290e5626e8ace87171bbc1ae93010b3a17142b2873f05c20cb41ca8761071621c43fe84e10afe1ae414c807b0d821c4c0ae827309b610146568588872b0d74980858307291bbe1ae93010b06429c1ca42ad8b060ab42c890a715590ab65568c5d0386159c863851b2182429c93b8ba9066e43ec377856d161e0ab42c446ef866e08ac08183010d710ab640d881d215242ac26b87f91805067e0cf81ab0dde463439f82ac8ddf06a437790a713b11bbe42986ee90cf0d74196857f26ce061498f92f100b649a494748558c7a1862429c1a913b249dc5238a2d10ba098c4fa4851a4c204721c5c38b15c10ab61ae87c482cf059c22a8006833f05ac0cf917a802316041b5931f23ce174400891e3066e37cc59b82ad1535213e1c58c2709ae2b52425c03b234d1ef60e5876f21f21ef23e0c1a315c9045608a8cc28b9f49dc65793128a5719748d542ad8df6059415685cf06290a360b286fb06d602cc1f491e30a56479a10dc26f06421f6410d87c10519086e37987d70fb21f34855821a884f0d8c213484185f2035a41bc00d001204922dece5f02723d2a295c08b1349148e09385bc8107148c295808301510ea637083a88b7b48042de43e185f20f823aac277259d03d63aa806907d202cc30280f487030e048f1418988160622041c0830e711ef60b291e306d60fa405990e71029158e1a585628813102442947af89e648e20d2ca3d034a117c51687af0f7a204442890f702ca493c40f884f1481207e2b786f90aa621043d947bda55e46123d7c45f0f5e28b23bfc77f07611ebe520884b255e207c42a87bd109e096c32b80af106e1ebc773484f8f7a213a42ad2af230a2146408844f1491207e520873f103e461487b884f948e1524503484b861a429c8c247bd8e82291a0d2c1a508be28f20d2ca3d034a0ffc8b641a58f7a0692423d0f713f9211687b8a08834b287c0cb89ea803f069400f40fb8af603ea2a4c5490c760ba406492ba8d571aac0dc47b585f605d2286c0970c7e14343da48438b2e210621d84be907733d4286c50d25750ea61d4823a8767407432183b29073274450c80e3141920de04b80951399207e3af8a488ca7152432945cf903e085a0e0c5cf038102b604380ac9067160c2c847e98fd22b9a28bc517096120c6572874315cd207e045881e803f16041b5931f23ce478c0b286fb06660e34424808b003d207e87c90ac902b18140d647ef9926301a08ec11d0fa343dc65047bf833227aa3c9c815103d1b965778641167d1b7e1b091568bd32ffc9758b5289d7296431d8a5c86731cfc36781958b061e4c6738753197104760ca811d056b06a4503411da31a04748be9371067201e40d486e5106506961af8579030a044410e81650df60ccc3ac8849056a1ce404586df107a0c5208ec11d032b06a4516414b833206a44f3411d823a052c0d48a0a829704743e8918d0ace01e40a593270352)) (q (ReplayFast.packedGroup 6 0x2d0c2b382a30b12136c5b882e500fe09740ad8aff0202143459342a3903642a4669825d15fd09ee0cc8b0a84bf003c51f42558eb20882027c00f2586066443c825509d206d4007825f16822c2c02785670f9d097e43c8255036a094c00784e90a762d0459e8b0b109a0e2431e88610a261fec12f9261164d09568538253801e32520ffc1990346293a0f3d2bd0e15070e6208393186106d60d5800f0b7106060cc8b1481ff066458e40f5801e2d0205dc34522b501f631e8c8e808303fc3aa400f8b06003c05d80f500821de49b884e123c602bc03e804101764dc412a404181ea02ec1b585810df6003c0b2887903860bd42cd81b50302156c86090f723c64c7c903811903ce428c8c391c70082010c8d28693093a14b41dd82f32592082a0dac0bb06d6070c2cd82f510f20d048f180c306d608ac1b586fb02ca479c90180fd0369070e2c18879001e03d41298583001e02ec07a8255038607fc3b7868083ff02bc2c086fb02ca160c2ac843b054601f62338441073a01f4384804703fe057212ac0f50b06003c27f84668387478c05d40f581ea02ec0b28581001e18b4203868306d61bec43c92030aae1d4412a801f06f60c5207ac00f02ca059c00780bb0b0205942c1862d01ea11641b581cb0ede02cc33690a10d8d03d605d8407001e03d413541b5a1f206f49a84105820a4e8207ac64b01e902ee00781b503861de42ce80ba8387003c0da856d09e6041c0ab807b0b9906d600781c30ef209ec18481c3001e1de497481b526be128c2b281ab17521a3c22e82ac861307a40e1427b83562d7a0e1c1a3038606d4007888915ce09ec184886b2156040c3e0427b8ab21d8434a93028387068c0e1916b036a09ec29f834d08c62ada1a6c56509c6162440d90a90613135c9af8a9c84f71dd457241c383462b9a0dac00f10f2160c0e181b504a743ec17b92e908ce15fc08c84ff073a01f485a8dfd093a1104237939f0e1106d60d190f7002215fc86081c3015e128c57386f5036a2b0c5368a7d184e440c190834d109e083436a826f10d61ddc3758d0c836b2b9c0e190f7002215fc86081b514de0c842868a7e836b00442b28a6514ee2a5c330820d01e606d43c28aa4838707a40d181c30aca22241ae857f21ee4d7c85a8aa114c6309c53880b50b69070e0d1829b001e155c0b288790afe43dc202862d11120d7427090b5001600341cf827b03861be41998315042e16ac31584550f0e10d4220927f092200ec1d98ab683872b9c5708a6f15ca215453f4103958a4bac53740f38632145a007c00f0206429c34481e901e62c5c2a6856521ee326c63c81c310c61ff45d5858910ba21a20e1d2eb16e503ce007810303d2479c07691e3016a480c1b58689214e1bec0b2887921ee004400f854d0aca13740e180f306624dc418a82b3215a197402784dd0aca14ec6468589103620843dd877d170a46ac3f9834d184d03ce26e85650a76160c0e586d101e60fc20e1c4dd0aca00440278bbe8207040c0e1830904a6326c63c885d16e5094e08190f703860c24007825306ce0e042ce854c87032d145d38bad25d621649af90a907150d9e0d58b9a84a732745ba8c7d10ba2eba081c00f0702159c87b801106120d9c2a6859d2642041c081800d04a612d426d804f0356316a1b3c01126be13742b3853b0b12013c40d90a909ae30aa109c22506ce03f4109813486cf0d9c2598185071e14944204381801e070c0d583810b3a487c61e8b611746429c42e8c5e8703003c2a6856509ba43dc0088309009e32f2184d0a7001d070e0f4800f834643dc184887d0386003c55e8a79110a21741c08ad08613068c0e1868910de22241c0855c8387003c05781c310fa068c6568abd15a6221404b859d0e422b2456690f714f22174568935f0ec221fc3758ef08387068c0e183951111070e0078cad03864d7c1ae85650afe0614076830883871374440857f2182070a28bc2c50ac50e562ce8ad6861313742c4881b100e0fc4133c87f15cd003e43c800f0a22150429d8c1f1516299c442859d07021dd45648ad30a8e43dc133873526be2a62007c1a30a2e1a240078ac9110a15941c08ad1072a299c18493711599003e28b868910de1a24007855d835e159443c8a91009e2b92007c00f1111145e2ae8ad3110a1674564839514ce1674564835d0ace21e4545857f21ee4d7c0c28a79153203b426b86d510d621b4402877b0a2d1c862ce8ac9072a167456485c921ee29e22aec8890b3a21bc2ae935f0b3a1dd40d7835d15ce43dc008857f030a03b443f83f110121dec855886d109a1c8454f455d9112167456b935f0aca22242ce855d21ee0044406888d109a2164854884f09ae29c2446cae30b922a02406c04f15d11576444859d06ba059443c86f90aba0ccc87b857f09c210148698537001611e440685b32085222e0d58aae911306ac556488789ba013a390cad909ae2ba2347c589103642a462d87210d1d22160d181ab154d220e03e815c838715940e1888290f309f443b8878910706ac54a487990f2182a440c1a303562ac243fc6d5153921e613e887710f121f60d18a6690f71594184401d8652007243ccc9525e2024493b8879033209f412e82b504d22bc442e81d5164921e613e887710f206648538b4090f309f464a8877a1ee004243ac15507fa140a41ac84905c2) (ReplayFast.packedGroup 6 0x6ac0c0805909fa43f4128873f15fe06d6578885d08ae2c9a02cc1a902fa06ac0c084a3167a0d2457f8b2f0e9e11a42fc805908b62c8202ccb2f109a21843db885f1006151435883df00b21214142839323da088c59380a715e106ae0078b390353065c0bec17d08be05f40d1c26900210666007938282fb05f4957817d07fe09aa0bec00f1672003c5db800f03720604380817d0ef21dba0bec181001e0d4c05c856b02c206e439f83250e021bcc6288c9700de21341af885910ca1e743dd834f02fa308407682db03a61f4c106826316f5065600784ee8323065c5a04181a14e2d040cb80f4823b1d5c08e416b801e2eda0a5c00f192d04ae00790a718a501e6198807906be095208ed2e90db24bb42ed856102c615cc9918fa10d960bbc3518439085903fe00781b881eb009485380788107003c6594079a55e01a60078cb0804b429c62d401198a2003e0d581a3001e45f400787d10022020c00781a9004a00bc3df4025804a047438081af0662064487d8a32804b06640da40118352287c007c24901060094556814b00d21c040078079035e43f43cd81990676159429f80111626060426e846903221624582881b103a42a44008b0d05261ab4242845d06110096041802522c201a40418025155600445588701001e01e40d7853f14e6169c2e48aa509c6115461d402580d21c040078079035e159429f801121fa066407a808f030213740c88589004a206c8548b0c81eb01a4007879b03fe052c0cc8b1916260a8c13a4083810603d42c180ff04d2286a07fc069001e098c55680f5a14e03d40d48a4681eb429c0a580f4810704ac1088083155e06a4124882a810706a4041816b0462290c42281a904620754198802f0a9a06a403482530b9243ec51c408380d2003c87e879b00f22c5c2a680ff0106052c0cc8069167e2c0459885c881ff01a400780790a9a1e6c87e8b1718b203fc59a81950b922e82108c211214e45f4124c06904c6003a108c12b155a06a41088afd108e06a41088a1d0022160c3178618842306640a58b1a832b01a4047800e825704ac0cc81a9002206540a580110be507fe0cc81a90022288c0a58b1e832b06544f741e78daa2c42012c08f04220cec0b1825b160a0b5c93480250dbd020e034808283ab167442841958afe0044034819506ba4d9c8538185017a292c09a8543001d065600890a718bd04ae573801182560044305412b825621da0c8c56500d2221a0b5c1a91441052e0348381001d04ae0b590a702550476034811d00f2003a095c1a902960c94095827d002205ac0d5833b21f601a403c856d0aca14fc58786a703cd05ae008916a829704ac52381ab002203fc0d18381111504ae0d5801100d2003c50f4011802243dc00880691942020e12d800e8023020c008814b106a429c0ff408382961d641af8083066609f40c8814b0256065413e814b0eb20d7c041833302d606461c683e90c0a21248f391e3051a0ac41598079220a1a14125871c82d705ac0c8414b8352052a0cac19914b5052e131814a8323064451f414b80d2003c0a5801103aa21443bc854d0c862eec2b28195064a0bd20eac069001e45ea0a5c069001e4dc4124918b00d2003c118819913be27a40ea885d012243ac0a5424980d2003c895419580d2003c5234069832a066412480690dde0ce40084195832a429c1304195832a09241a0426184c206560d58249032a16e2130c833049309841c58249214e0e22130c38b070a098441a438b84921e4c124819908320986034873f04c10e1612480690d8a1cfc0cc8069161609869518010849309240cc806904c2004434d4249a6e201a40cc826100220ee20cac0690e7e19a400840698b0601a41248195070a092403481a90fe10e161c2873f06660924034822106ba06643f6438983461fa21c2c24900d21e4a1c0c54302320c0419d81710b0a05d2124c269049201a42c190a70b21092603483410492098c0d18a6e849306a40d189d908b20e04199873f1ca2068c0cc8219015e161c0348ac5012e092451f835d0b3a4ce42bf8ad70dd60eec43f8eda84930ccc1248a5e870301a40d188308683068c556874b15cd099e1338ad68337312c960406980d21cfc2c183410a32066c32f81a30701066e034834103350e06570875315590d0603486fb04fa1cfc1af834102ca268c1f480b30c0a479c8f182b307020ccc424828d062a092c03c911d0e390e060d183be86830d0419990a519290d060348199083101a69b8873f07820d04034827d0e7e15f487a8a510db20bbc974932286831cfc0cc834086cf20e41a287f484f709ec62e434d826a060a1a2c0db01be2a9a1a0c3c10bd10c261c992c283c3078423c42f58bda079a0dac1b50022278a15ac65315c90ab683d83a885471d042a4427b89461fba05dc3190175097e5358522832b06549a6408385fa020a129c53d0349070615a8b8a836b09f41c2416787de1f22080c3ef074d03ae01a81c0801f06640da800f0ef2097a027c16708cd003e0cc800f15e2003c0278199165d013e027845d01d503d60cc8b4081d706640078b3d001e06d412980f50a76013c080827b09f20b9412e838315fe03ac5d8427b835e2dc443d40f5820203d2075c22521d6027c0754101809e1174007810103322cf2080c19910f2003c0da804f04a609ec190812b0a76))) (q (q (ReplayFast.packedGroup 6 0x429c22e876e81ef003c853801d0a9a06440ad81ad036a03dc0d141b58ab611b490384f309321a941c181590216028a0d6c07f02b7003c0c890a7003a15340ad84f309f206b407bc689264e164439780f6835b003c250865b035a16448458e9f01ce0f44065906b08823caa0d6c00f0942196c35e872f2026398496183d1019640042208efc82b7003c00e854d02b6041c4d84191a14e149a0bec00f185e2d8c5ef8c6b181a466c0da4161885241ea08ec00f16c62f7c63581b5181903de007865b0942407a073c00f18d1010613183ff001e0e044d8401d803a097402c401d80b243dc007801d261a26c200ec05904ba016400e8bd721ee05f2012c575058100760d692af003a06b4020802508be1cfc02c90f7011e039c07b874903a503de0cb8b4281cf4bb431890e101224ba402c90f7180e09ec58d8c4101ee15ac234845b1862137c25888090fee039c9688c38804b010400e873f035a0164012810988be023e04781090e9e1d1465c410998ae1d0462e408f996e32f43a48c5a8083007439f86cf00b100961b0855502c60cfc97486d925da176c36587b5095d007602c825d035a117c02c801d004a010487b808e80830094020801d035a315c6038c5d09ae21ac85593b508ae30e2020c025003a06b402081e5185603cc65e408f832e2d0c0798b10808306b40f28c5a804b00740d68059094604742b9802509fa43f49038041011e05840cb8b11167a2bc4162863d033e04245938429093905860478025035a047427e9207012243ec18b90fd0ae6007402c84a318ae2d7c31e8109093a0e44214867718710426356913d10c21df433f865d11f6449a047c1ad023a0644020d0f700b100960d6811d003a01640128041032e042460b8b2f058a023c1098b73033e31e2084c84d10ca1e0487b80bb162101060d6801d023a009437985730aaa01640b18c4108d21514426885910e21e7460381610ad60d3c40780b5080619ba012c05918b6065c87b8b40803b06b42aa805925720d8400e8041004a04240cb8b43165e15a41a5884d0bf2216416190a90e56077c36882b905f205d2084c1ad003a010401287010cb61da43538c5707fe2d7c31e909708ae195a020c555008100960d692b9004a07945a04025832e0092020d2e909fa1da495f401d835a01642518041021206b495c801d03a7065c59e401d835a074c08483ff257207640cb92b9165e15142b986fb00b20d842aa84a302c6077c0ea8537259a0bec21d82570cba00720ecc19715e104260d6805909460764020c4fd008243ec903825105f20bec08441d9835a4ae458d856b02c2074c37985730df6155402c84a302c631042348545109a216440784030a6e07560ec81df05ba09e423c41d3835a047495c8191832206b408e8c5a82130d840ef82dd021209e415c815d014645e41538256835b016412e81ac836b0c941b881b50c69072e0078c20836b144410d41ad801e004402c8197279d067e3208097044e4baa095c00f16f503d63b780fe80f3003c59c405980f24abc03c930d00b206b495c80f5036a1c04095933b180215a41f192e707fe21ac85581e9033d06d603c8059261a429c5ff41ad80f24c3402c817d025506ae3a78bfa82fb065c585412b80f201649868bd6815b4bec3854079801e2edc02c807902fa1c0409581ab06ba06a405693008357003c02c807926be04ac0be87010b2206ac93b838116f6217464141ab801e1c042c88bc717f21cbc5e9831f0ac504ae0be870100b201e49af91e723c6019c0d683310ef20abc095931305c20d6c8e3918f0b9e06ac9ce412ba6e21de41c089a30e7e04aa0d6c07906d6478c8f3817d0e02128c0b181b5066e49dc9898df306b6463c00f81cb035a2df414c41b5801e01645fa41aba1624e2c8e24079801e068c0be870100f209a403741a3801e26c20cad0a7015b09a43b34079801e016403c80ad0ef2325a056c00f03520cdc056819721f62caa056c00f187d01e602c84a308f606ac03c81a9032a1d3400882bb05c221d203cc1ab00b202b403c412b801e1c045a784a117e6083442e938926e62f8a056c70108f6058c0d4833704e2305416b8a9b0b664994989407980b201e40b1812b03460cdc60a82d724d249dc98981c9015906ae0ca8263002106a60078bf48347003c4bf405980b206a4957845f04d503d62e0838104d501660078bb7001e06ac07a83250e021bcc02c827d0946068c1b681b50b221dac9af86eb03321cbc7069021228a07bc3eb8feb0d16426411f92ab184106d60d181ab01ea0164123800f23ce03b41b6827d24061cbc1b583250e0245143eb87c303961b4440b8c208347068c0d5c00f01ea1c04037800f01ea0c9438086f300b209f490181b903021cfc15787790cb612840d5838116f2195c89e8df710b24b5495541ab801e06e439f8c1110ba0e045ac40f581ea429c5df40f582fa117c0be81ab01ea429c02c83ff03d20c6465e8cb7170a32343a4850c835701640be81ab23ce478c1ff80b501da429c95c81b50e7e1a020dacc2b068e02ec3eb87bb0f86205c36890ad0a562e120d5d0a7255e316a0d4c38100b1060600786aa82fb003c8538cb080b305f40c08059035606a45a18aff0e8a074c59790fd0369074e0d48059168615a40c0817d0e8a2bfc0d5884d10b242a42d7845f167901660d5845f0352) (ReplayFast.packedGroup 6 0x41c27b83438b3a429c0464341820e4c8411582f7060213cc32d84750d720302083c107264208ac1808157258e01ec060433b9d563abc1e384411d5902fe05f808c8673441c14a43378646057c10680930f9a1e541d842a5812e1904152841a85ab0b542ef43258df6023c003431982523e1218bc48920050c3625284a71f390c2617b923c823b047462b42f5967a1d3c5a042ef97f6037c56642d38ae616c2160c56f09ee1eca15dcfd52066090c78142af8fde09ec626425f870e42b2128c43b0eb509365c08b870e822e12119cbfb044a105411841d583de0634126419580f200bc0be418ba1ee06420b8c251031a07fa09bc25d02d609740b8813703722bfa09bc13704ba2efa0b8c13704ba2efc12e90a7032904de12e826316924abc12e8171031607543a082330c7a04da10eceb11d82050c76b41378ae204dc12f821d072e2c0c0c68a8284bf153c2cb84fd230908760ca821c846720442278bc0843b2bec526815b15e907560c581710c7a1c04131826904ba075401784570cae02bc77385fb012629da0ead2af031605c4131826904ba115c31e87010cae02bc77385fb03a906560c68a7e83170dd439f832902e218f4380826304d2097422b8657031606547bd81d5012e37943c1859508b64b0c1e98ed683ab2be40c68a76832b115c13192af015d062e3af863d0e0200bc0c581a5033a29fa0c5c5750b3a430426881af046613220b8c26904ba2ef209bc09314fd04860df8f2d0a1d044e59e8b410c762c9a087cfdd1efa12ac7f5407d881a043c31f807c821f209c64540fb94ca18f456340c389da2bac31e8b2881431b94592409d94da20a4561403b86fa03fa017c02f09ca4abc04e92610142429c957873f0186043c9b882650cae00bc2ce9261034a0d7410e87e7007603ea087c1d903a621740ea40fb86fa034a061c02f043a4abc061816a807700ec97840a18e4a4abc0ca92af013b09a407f402f8a9a007405093d1013a0cc4017873302e10276198809d02e102861ae92730a9a00740878113239a153400e810f022616a40d292af214e1de4978847f238e0282069c5bd028a04ec71640a18a0a097c17882d304ea196c74281391ed1027604e835d014203ec2a6801d248a062c28d8137263e0484116835d0662058c157818501a60c542909244855f146c922428d8ad233d2130c36b247603fa12dc2c300220a3412d8261032e0234033931300f2007493b854d2642041c8e38154851b460410d8011051a02fc154c1a102f90a36161828d052709c400e83371be6429c2a692691552043415e81eb02a90a369af87da84ff10dc29b4279863e4b62007c00f1595069600781a480df003c0374275801e1282132c00f16f10986007872e84b7003c3044257801e2b7a12ac00f1905094e0078a3084a3003c591424d801e2c1a125c00f186d09260078b4e848f003c5f1423f801e2842118c00f17d5089e0078bd2844b003c5fb4223801e275210dc00f1479084e0078b6a8423003c5ae41ff801e2b020f7c00f151907a60078caa83bf003c59d41d9801e321a0eac00f1969074e0078b7e83730594186924f103e20420d5cbd703562ffa0dbcae50e9e2b820dac085276106ce2aa90c7013d06b637e86ff00e9056e3bf8442829b003c5ce81a114f5018e03183c2811b003c56e81a118a1019e0078263029a0994007826300821f6c8f380fd240616048f186fb02ca056c19a82e303721dbc0d981ad0d7e1c4c38886bb226e096423c808d089a019c2048135215a01ec85881b70d7106b60d9858123c60cd40e282e30c9e0a6414891eb22c6105c11d808d0e2a09ca0cfc00f0c6d064600782a8831f003c13f417d801e2b720adc00f00821f6c344814d84ca196209fc85925f229c208ecb3d031e2b8207bc711092d027e00e854d017e155404f824d0455027e05f845f017e115c00e854d017e027c07b90a709ee15bc2aa85970ed2047402084d30e7e04fc0cb8b41164e2c445788b0b058a067a09fcc5716be316c61c8329012e070c33b411d8aaa13dc23692070932108c352409f817e115c05f801d0a9a13dc04f820502b9042e08586a6813f02fc22f80bf01ee00742a6809f081e429c27b856f0aaa165c39f804102c61da4269811d076610fc21b84c704d5047609f8c3116ce31840cf8c728217065c33240f788b602fe05f80f70d3203fa07bd0a7017e1a5c3b740bf803a153485380f702b6042c0a68153023a156c05f846d21f6481c3f5849905f217848d183a5258e170c26a411d801e03dc085815302b60b0c853865b0942064408e8591211641fc008817d17be31ac6318c6d069617e20bec3d32096058401f861a823b003c00e854d0d1226c2085c15b003a1534085809f817e481c27987eb013e219a085c00f0322056c07b82c3214e010400e854d0cb6128408585911d3e422c0be932704560d0c0668eef02c2412c1eb811d185d05f616182dd02f9042e00e854d035a064434480ff0af20da487a866724760bdc00e854d02ae05d40b8810b099a464c97041ad8082064400e854d0d1203fc22c857906d243d4333923b09820bdc0ba817124324b820bece9f211605f41eb80cd20960584777409f844a055c30e809f0c89064602090a701ee0b0c00e854d0ed61a243b78459001e1cfc008819715da2cec0cf8b2282b7056c22e80fe82b7)) (q (ReplayFast.packedGroup 6 0x92c12a825b83220cb499c873f04a7217409b423f812e02bc0ff819f04b60844320868d1d8104863a38120845704ec0988f348447057417841f581aa038e0ab80e283df04e409e8e8283b307d430841d38e7e03fa06fc12701bd06fe2e8913e83030ecc05b40678e02019c1258673037e08ac0c08a1a837f45cc033c1ef26be019c09b806703de429c0a6d0f70299019e853808d037e1c04125867301fe17140f781650df2019c1ae875903321bac11181d30afe061408c82990e261b048ec91370992101431f81d88447019c33980ff0e7e19842b4812b26b60f6a0f7d0a7032106fe85383430321056e1c980b6826743a404f40e788da459205bc0b7026630c205bc0b718de117c07340b781ce02dc63981b9258502de05b8c7501ce1d049618575005e2adc0ce8a29218216746078c6709ae21ac85585b708ae318205bc0e7026630c49578ab7016e31cc3af92c3037e2d9c04981ef18de18f40ce8a290a2a4c24632815b17c107be099830e837f04cc1318c308267039c1b681a7034228a40d98ab682431ffc54440e38266069206ec1bf02620482007c00f044608fc0718252801f003c06e81ee81d712040754347874a1ad41d14345a1ee43fa0dec1bd088e1cf219fd0f7038104560e6811480bf15548f681752582017c0c342a5868a0a94332833f068a4abc13a43458d4e0d14509809f03422a421a2c1a70d4d0a961528a13005e0674548433f831a2a42152d0f704ea2e34152845717cd0a9619f827517fe2fb422d8be1054a098c5a9433f867e027c548433f83421a9a16bcbfb196e1ac464c425788b246040d2424b832a092c10d421184220684537424b849601a40f48269214e1f6a125c1e904d202fc2b6801d011907fe12581a103fd077e12b818d03bd06560ca91808427015485e8102812f1ffc04b8212832b064c093819485270b5c149433b94361a243ed42f185e20692192ccb9256e309a188c12f02723cc217dcb430e822d0216fc6c915c90ab60978e2c852f16941cc421d843a0922112c1a508ae086a10ec2250c7a2fea0f2c551080a181a04bc097012607fa0eec6f90649040e2fa922a804f041c22b802705ee040c970817506ba02fc14b4103804e0d7417b810708ae040c08380bf034a163c0ba916e831304e40978f3a822f38c40948e428207041c013817f06ba0bdc05f8457219e14740ba8296804f009c3f380270af6062422940df86ce0d145424027a1ee040c17d82f9020e059422f802703721a141354027a1ee0594083810305fe15ec0c2920f08760d2422f834f08b602fc22b80df022e009c3b4842a804f041c22d80bf004d045e0d2802f022d037e0ee8165020e040c17f857b030a483c21d834908b60c4405f8457034a0794017832d065e037c01f837705e1037e057845f0cae069415686230bb2011c10480de83cb0024083845b017e115c0f292c123da0a5a0f2c165020e040c17f857b030a483c21d834908be0d3c22d8311017e115c0d2821d011e079210ec1070af60614907845f069e1da20f2d24b224a079474482df1cf907760b2810702060bfc2bd8185241e10ec1a4834f08b643dc18880bf068e0d6c22b845f034a07740dc833f22dd07762d083a121ee06943ef8769005e0cb41978379015e077406fc33b2222087402680db81b6037c567433b815e444419d434788b6115c2d083a108be069428e85550aa6133c2ff8297065e045c156c0af034a4444156431182060bfc0838165022210ec90742ef97f6036c17742b385663a4c33c8e98856719d433d8e9a82070acc08142df827a0f3471542b39e42041c1a7920e83cb079482c83d920bd07961e786b28207041c05f8457034a4b34081916e82d30e8437081688207041c22b92cd21ee117c22d80bf0372040c0eec1a5022f067453a819d15722b8455982a31575040e083845702ca040c188920f08763c841a480bf022e081c0d2820505e1045e083845702ca040c1888f21241e10ec1a487e721ee116c08b80bf034a15ec0ee826303c90ab619d813d1daa3b1c1e48ecc83cb00fc87385b30b561ba41a3837d06a5077687b80bf034a041c1d982f104c60df487392a70b460e82088c54f0fc5040e08384570206041c22d80070e7e117c37c86fb017e069404792a7259a0dfc1018205022202bc32b824d05be077403987731982087c67641dd888a33240668d0082230ab40ee81108207041c966834104c6040a088c19d156d040e083857b030a4b341a08165062a040c28f859306920dfc1a382df0565040e08392cd068207940818107241e15ec0c2811102ca0c5421d853708e620f21adc1070af605944214103820e115c907857b030a4b341a7845b017e06940b2837f0e7e1d9409b843b0fc60d84081835b033a2ad455d937d14dd040e05a80730ffe033c3c790ab033a040c5724361833a2b121adcc8918e221745b2435386a604ec09e8fef200e0f247fd435386a63d6c7b283c91e9d0d4e0a48f45079a3d221a7c10702ca42b405984cb0876164c36b43418682041a1a5cf61027239ea1a4c58f097d0d1e91a859683cb041c0f281b9068302fc22b8297a2de0692118cae10342315a06ec0dd0461041e08380bf045705e40cac195033a086a0ebc63d0e82075c386410790e602fe2ce810709ee02fc1a0822b05ee0c049908475052e072406043418682) (ReplayFast.packedGroup 6 0x111c0538703032f105480040a7814e1f8472b40a7814e104464640a79c26096c75f40198032165410380a6823b40247f980b71cbd041e05f9203074e478a053c20508520062027c04f036606948ce8193034e2c7431d8b12809f067c0cb811d0c76316a00cc5d50c3e188423380190c9e098c07a40198c3e18842338019085a08142ec85d70baa013c3b7824f07960cec8c38434809f12743ac829504ea081c1f4845124c205748b34019885a0de43ac82050bb2175c2e985d50c3e1884233804f003214c418582fd03da0a44131821d0db609d46ca8d3f050a35aa027c4670abe155c0be8503020e063a00cc61f0c42119c216837906be1cfc00382050bb2175c2e985d50b461d448a983c7014e0cc412e9265062a1114027850b003207cc25d4445803a14221e3c37904ba187c31084670bae174c8a9842d06f2098c6258751080a15f42228731092a12e41e384530a12480c9b74445885a15f41bc835f0e7a111c0be9367031d0de630f842d0ba61754310876f049e0de423383cb05fa1c6419e8751078e10d690a826a885b174c2ea861f0c4210d42ca842c886b10d422b8443840a081c11144358ba6175430f8621085b1d9c3b6833306f110ae0c680a08853115c11144239f5602dc722441b9f7a392412d8fb48833391412d8fa8882f174c2ea906110ae096c74a44159cc2096c7fa440988123a7a209c25b01963c4a207ce5501963be2206cfdd04b639521f6cf191e12081c05b8e1c87d30fb41f443dd87ba3c1a204d04b04b641aa203ce631d363a7c7388e4d020600e42fb4403829e015c94343f59856301c3a78c2687e30fc414980b720590fc673e82531ce10fb61f68e6d04a639e21f6c293016e40a21f4d03520aa096c74241879022478c0c384d90ed10f8e7848447208d0ede02e83b687bf13dc8c343798f0e119a1b4c36906f10f7670d80b71e2d0f6e39f85930f4d0f6662b8b5f0c7e30e21ebcf8f1f2e096c71e43658a0215cc1b2938b0f550f5614e871109350f461e883d504c20a6474043d59cee05c482843d39cf60d2481543d19d1641bc149905a879f3a64832825b20890ece1c38e811cd60d0c7454387870e40c40b8903a870f0d2405b906e85e30bc473b8e8104a639aa178c2f120620a4c81342f1816e096c82842ad879240ea0f7d05d207a096c74740fb8b5a16842cf81b0813b0274537863f01f5045e08b8139025238fa08bc2ad1e6d037e1c38738802f04e4735400f87421784028907b0dc217948928127001e01cc00b8e8b1c2a391c746828b01be3a443818127001e037c09e816d1cfe2a4c2c7816681bf165409e8e7e802f049c00780df0b2a163c2c5807307421694028907b0dc2117c17783cf05664e3467e81170872005a06fc07300a241ec3708127001e117c17783cf01be10fc22084330cea07ba06fc12700a20bc489283b3034e0df406f43cf8e7e19ec159844708650f3603380688797286c90187da87930d0c129905a864f024c19343c78972461a193c20d064d0f06553815b15490efe1d68ece87730ee47818f0b04aa3c521dcc3b91e020d0c78643b984a6098478243b39d123a441308e7c87633a8c75283431d4d0ebe1d68ed51d9e094c76443ad875a3b1c12a8ecc875b09841a18ec4803b00742a641c9808610a48b1409f8082027c045d2770115065e1c2819703910af61f682bc87530ea4130825320790ea683a8255206d0e9e2ba836b2592116c22388530c450abe15781a104cd0e7673d8e8704a639ba1cccc7f012a2b5a1cbc36f18ad0af635b82bc832f0db40cb81b3034e06921cac36d034e06840d281b314dd0c5e23e83171ff612ac8064317894e0c5a1c9c55507250e3e0ce819314a501662aa8059071d0e4e00e838fa58a1532074cfa521363de47e880d1025203a21c6c5730b2a4ef21c5c32f1ca107fe8f380b307d2478c0ff915e87132a440c68b0a870f205439d4369831a0da21c2c1a103910e060e48197832e294a1bccaa7032e29521b3d35706cd0dde2a783dc86e33f047dd82531f650da60d08b1486cf296c0d08b1a86b71ef4811435388f21ec21a7d00b1fea094c80040b787aa02da1a4c3d7016d0d0e1e980b6861b139c05b42f389be02da14cc3d1016d0a4e1e780b684c30f3405b425b879602da12ac3c9016d094e1e380b684970ebc05b4189875a02da0b8c3d9016d013e0e9804e818705c406141178312045a06fc0df107105361fa814c82673594099423f86da027a108c12726c5040e02a810280b308f402c41ff8996104a0d6c1ad05e506c687781b10e35077e2e2856d260606ba0e4cb13031a2a920cfc1a1032e13ac5294171861a3e642559074829b069427e912481873e5c82784a920b901ce03980b68143030c050408b825609540b8808b029a019c00e81af0526431c28f851b0a3a4c4c0cf8137049619cc07f823d2432475421f917f0906119a0cfd0c70a724c4c048864104a61cfc66381370d5a31ea0b8c08b03460536033801d020e06ba045c08b0422022c3ed814d00ce022c0cf81ff10ba1cfc03387db04c21642045c0670256022c0b8813703be217439f80ff05c219cc12d824a81170b840958299026e08f4170835d065a4ce40b2823f015e019c0e8806f00fe479c8f1801f01fa030418a81c90116220a187c0bd026908fe095806708ce0b8c11f82998ce6)))) (q (q (q (ReplayFast.packedGroup 6 0x35ec7df81b1222e2df483541218692081482f405b9cfa0e4c02d9005019603347898ed3040a072482f83492059016e1c98e7d019603347898ed30392016c057902d1f7e08641a48f63151e417c3cf869903e642f47ee91d700324374836411da00a069409d8f628127063457340918122024c875817c809f396472e8255009d044e80b8ff904aa401204fc09f23024d7c10d409f805e05f40ce935f04490236046809f04ad02e600c8686816f1d7c94e40a78b2a00e202ec263015d013e72b8fed05323fc2026c19d034e2a92012c07b004900e601c83c9055a09848134039a06241bc12a9050803300e413185d3009a0174027861f003217542ec8205007203fc22b871d0b4616848c88207026e0974338805901a6069202cc0ff00b202bc05b80a716da3ad41438c00814f02bc0538bfb0242198477040a786aa1bd4053824d041a0c8414382832222359c11440b79cbe033476040a7a0360a1c7e6404d80ba013c30f80190baa1764102803901fe115c2e9871d0bae18842d185a1040e098c09b825d00fa19c48c8804d0172069402c809d01be029c22083f1016e13f416b8661032e412206fc15f009a01f4126870308560c8410680ff017e4d7c28a81af05ae1f7431f8c128173064c0ce80a1005e027205bc66b201d017602e804f0c3e00642ea803901fe115c2e9871d0bae18842d185a10b4a081c131813704ba01f433880b70812093405c80df005e009c057809d0dce024c77687271dd1037e05092191ef6063404e40b99022028405c8f1101be3c2205bc61f0b42013c2d1803904ba19c42ea80190ba61c7407f845700ba098c03e81370bae18842d28441086e204405080b91a423cac1f68d1f1e4a12f439386e71e510176027861f0baa00e42e986210b46168410381f3026e097420b8fe50ce2110484782431e3d013e00c80390c42204c027805d040e105a02ec04f0072006497a84470c3e175407f88110cba204c22b85d30e3a175c310820704c604dc08e80b90141013e00c80391026187c2ea85d70ba61884027805d25ea111c38e80ff08ae4abc053c0b701fd013e00c803925ea111c32e88130d9e17542e9871d040a17642eb861f0c42074c22b92af009e029c05bc81104c602ae215809c814f006437d82050bae174c31080aa809f074c40892af0e3a464402781d31022029c3838705016e2ef459e8bfb01720a1c77a40b78c2604dc05b867d1616296c593883f0512025490e40b781723c1c787820704b6386a053c23515c9013e3818113031a2b9201cc019040a174c2ea861f0c42029c01c81d324ba115c04786cf009e081c13580b7045a1c0c62d824f0356073c13882c9036606840db424f98b6074c16282cb07ea06940d992b9036e08d60c68b40816f15c42ec85d5088202da116c5d30baa074c92e808f0ae217642eb83e9045a46cc1e287371f9e0f7c163422d83a617542eb85d324ba115c04786cf0cba111c8f18113072e047405c8bbf0e9e2e7a08ecf1107c6037e12d8e1c80ab02fc1b3404f8c3e17542e98019014e00e402781d324ba023c3678054816f10fc21b91b3078a1cdc7e782c7230e4c541274055816a478c1b78b9f01722c6a027c0190072187c2e985d503a6497404786cf08ae029c31082050bb2175c103826b009e10fc2238e1b1e1e096c783404f8d9e15c48d983c50e6e02cc7e78309058e461c0d984f726860f7201cc0a70c4200642ec85d70ba617540279045212e3f3401c91170f3e42f402a8f230882017610383ce80ab081c0f983cf1fd210fc0819092809f029c00c82050bb2175c2ea861f0c42081c0f9804f1ce2412c7ec8fb70056445c3cf90bd2286475c8268055205a110421f91b901be412202ac5a10b4a47cc8f883b6809f174c2ea80ff24ba17642eb85a5016e10342048055088e10ec0278e4d1cfa00e488b805d0239013e07f83f108ae15c40ee825b1ba241640278073019a163c01381a51da614dc0d984fd277211e20cbd06704b63a6a02ac4131c3e393473e80550072445c08ec79f217a450c3f291f3076e3a8414d84a3230d02de07f84570ba6175492e85d90bae1684220843f032e00b405b811d20fa1ea4920804e823b11042ea85d90b42032c78d8ef70f5204720cbce1f080e395208ec11d01be103a08ec7ad0f42445c0658f2a81bf17d408192831de5029e310861f003208142eb85d30baa16840538ff92036081c07f8e6324ba15c422b825b016e401480784410f523bfc7c4818302f6044a053c6210c3e077400c82050bae174c2ea81d324ba023c05380ab840e3fcc0f68571023a397c12d80ab1ffd029e30f80190ba617540e9925d011e15c431081dd040a17642eb80a71ac23e9c1038419084602ae21f8437097a0f148c38736814f187c00c85d30baa074c92e8457011e1b3c2b882050bb2175c31080a7034a081c0f9826b043201cc66b8e611cae393c38191c90f3e450c64684111c2608d411680ab1f9e46cc06f843f09460edc72c40ab9cc21c0c5ff828b1c45029e30f81d3036600642e985d524ba023c36784570c4208142ec85d7040e09ac05380ab049e09d427e81070522042c0cb429189ee17642ea85a10b4a3f3c1b286ed23a509d60e981b3069e1c0c62d81a115c9093e2b8843f23621cdc27b91f8833f388c7a2825b1e85029e0e9925d011e115c18491b3087e) (ReplayFast.packedGroup 6 0x5d41b391cb017e4c9c1808081007a080c16380c1849e090a00dc01b001a0054020408384c605ac03480990296042c39f800702ee111c11f848706ce009c2e280830a5a4a7c0f08768810708dc11782030a6214b4324864d073606b43548477062a330c060836302fe01ec04141778a5a052c0858453060e0d9c11c8176860f43dc8f191a88083020402082fb869a0d9a07bc14b02d6042c07b916485d7110421e91cc85b7460c0d242cb86b60b2c25284a71f250b2e1758f8a858b096499642a7840e027c102822284d30ab47b2424f849e401c1298ff0849f0eac12a82a68023004403f807b013e093a121c2c51ff908d67ef907104863c52099c07f0382074411a82690b3a098c32b80ab00710046044801104c60152008c2070022022403f81c1013e02bc88883be811300ec0d9401183e2080c03f807b038210fc1658263026e110416d8163020a0a0c110813307060cc4044801085b70b4c04f80af22220ec2169c09f015e444416982db04863adc1a18eb885b73b2c1a18ed885a73b7c1218eba859702fc164c1b306cd065e0cb8368858b3fb41a18ffa858318040468066856f3d6c7a782551ec90ab6156825306863d72156cf5104c23d32154cf510c2a3d32153cfef04c23fb2152c25504a641da14ac261207d039e0e881ab01cd0a461b483c102b60e12043c837024a0e8c0fa82748023021c008402d805a004205bc0b700210426084801085130f6c0084187830e0042083c107002100960128010850f497400840a7814e0042141c393002109f61ca801084ef0e34008427586ee0042138d257002109962dd801084af0b4c008414d829a0042127c3470021093685980108223044400841e583ca004202fc05f002106e60dc801084930b040084247a58a00420d9c1b3002109061f38010847f0a9c00842358f660042119c4d9002108b62cc8010838f071c008422984820042113c3b5002108869868010843b4c24008421b8dba004210bd2a70021083695f801083e7206400841e9a3da00420ead1e50021074e20e801083a315bc00841cf8b1600420e5c4f10021072627e8010838313dc00841bd89ea00420dbc571002106ae2a780108353140400841a38ae600420ccc757002106562ba801083231d94008418f8ec600420c5c75f00210606232801082fb165c008416b8b2a00420a5c593002104ae2c780108217163400841058aaa004207ac5530021036e2a88010813f115c0084097827a04e47404091802214bc2908529062614cc025809080a7067404e404b8022025c183859504d21be437d8053013e036c003804b252a03d41bf8203033a098c22b86f9013a195c676409780a6027c06d80968097004407a8053013e036c29483070df213f432d81050096054c1dd810b19ed012e00886f909fa196c003804b19ee33641b786a68097004437c84fd0cb6001c29483070df6053c0258185267a4cfc582410580221654183822081eb0044029809f01b6165418380f5011a08840ee40f58022014c04f80db000e1be437d80f5034a119494a40f580a6027c03980db80221be428083fd09f6118432d81a501b604e46a0819d05be0a9206dc6f90cb633dc66480db0549027e0088595060e03d41f2845d07f60fbc3e2827d0df21bec047809f0a6903d604680110b2a0c1c07a40ff833a2b8207ac7c503b9027e6e98df119be36ea04bc01108be0772048c59708b60f6a046c45f0021022e966801081070b1c18b407988b60042037c3ff002101a6200818080cf0064311401fa36200249234011802209a40468011802200ec0be801f013e063a00fc01100ce03fc00f875904c601a4057809702fa07a40c6807906ba16742bf90b50dd6066409b80830cc2111c775401f8022019c1318069015e05f407f81d1011609f4037865704ca119c1af857d03da0dec12e807f031a10cc03c809f09c2007c00681bd062901a60348091011605f40088263025603d40a5808303961bd41378351066e062c0b5406982fa004413180ff03a607a43ac8069032103d604f8190812303fc03381d302fa0044131808b04fa07a40c680f50eb201e4034c069012204aa07ac40504c607443b38079066605941ae90f709c215fc85a81850c5a002c1cf8105062a085c2d586470f0e439422a8441092249fc4258180812343dc193816a80cf065410d401180ce0042045c1a30e0203d40ca82250122098c045817d026e074c0d181e9064e04aa048c1a300ce074c0f4822704c60924048817d03aa0c9c19f409183461c04033822704c6087412481d30ef208cc43087b7012209740e0409184c60924194885d25de024412341a3879a06a2033c0ff06da1dbc0ca821b00ce08fc15440a385f62cf201dd2af0075021e2b7837509ee0f6c05187b9010e172a01dc03b034606ac00e84f9213d06ae134926108cd00ee134803a834700bc8b940a3814613dc16e8d38832f056c086c3850701028e05181b705ba04340d58269032e03fa051c0bf034606dc16e80bf021a0d64134807900ee07c415b8277031a05f487080a308cd06de0d582db021a05520d5c0bf0345065e134876703e21cb2090c01921b9016e2238441004d00b627e8e7d0726016c232802d205a05840668ed2805b163c27e8349005a048482f900500324374311906d0b5a180c7ee91d70f5a1e840668ed303fa)) (q (ReplayFast.packedGroup 6 0x23400b80c5207500c67e38f1d21023f8c8418f6d020642fc018402b802e07b47358e8b19da175c04f83a1074a06ac004926f2361005e0f680171cd633b40158e95013e025e07881b7086e123a015c02b012e132404f91b901c5025e34e809f220e39240158e8101d638b2015c02b0986025c08b80a2812f00ac25b8ced03da0792015c09f0d6e394c67681ed220e198c7248e2d0356124c24581b708963a5429b8e1b006211243cf82131d25005e0f68017012e00ac04f86630356122c09ec1b7086e012a015c02b0986045a04bc017005605c404b8f66805705c409e81410d6e3f84220809f087e3c5c0d2910720f200747e186f70f5a1e840158823018e08640578ed6828305c409e8ddb03da07440a081ab08da09fa0a0c1611dae11040638f16827b027c0514131895a11e2051c1a50392070433140178c2607b41c3801702360894309838702d60a0c7c89045011a110421f92411e0e0d9c0bd821b03a6028a08dc12b039e470421b809f009606940e49154802f005c7a94083810640ec7358299204d020e041834904aa39da080d0111fe609547ff40f79e7e095479e40e982620b3c941405584aa0ab47a7816b1eb2080c7a181f11e8204c47978055098a460c00793270542067454e4055801a4ab491f829b088e47cc7aa90bd0cf220b4154400f80aa003c07b80e904aa04041019002820304ec7b040e984063fdc09d8f5681cf0ea482b4055801e039c093803f00aa02040308f9b0406039c098900c80ab003c8e8803f01ee04ac0b59345250e0154093803f248649049a284c902c201440b9818101d219ec89840e99ef204a47d2405582d6073c23d811b00aa001c70780e90bca040208dcf7702523e8a007c0f701ce08fc00780a587a6095414c8e6e801f049c0b5800f0396124c1a5829919f23a8474e8e2f010e04a47208055268e0034004843b239901562648287011a0bb2007c00f00e639ea007c29d09923b940b0816b053233ec67c8ea11c32392c33d821f023638bc0f4812902da390453780550dc6003a02ac1cf0256107c0c08537097e0bbc02a8bb90149046e04f83a281ef03dc74781391edd03de7b7813b04064052073c12709b60c3407380f70236050482e813d0751050626d8261068640ac09ec03f268a020403084d5035e03d40ef411b823639ec1308e8e82370a4c0b8905c81ef051c07b80e7024e0c6c09e8f6f06863d5a07bc13d1c5d039e26d809f0582039c18680f702360a4c1ce91252516071c70c854d0731046e73d81411ec103de1fc820901ee094c80181431ec103de7fb81431ead039e07382071d0d039e09c8f6a81ab4134836825b1d41031630080668173180c03340878356073c245804a8107416c12d8e8a80eb17f4033403d807a417c81683491cf90156298852f00a9015e17a8b1a805b00b401ec03d04aa0a647384055891a44da025c2890a6e05f4020c2ff009500f6748825b207d004e00e82af26be0d9a005c16b001606440c782630cad002e0ba86910016004c32b8239090d004e853800b801611040058013034a1cfc003810b029610dc4e5821124820a24036801b81aa0baa005c013034a1a4400589cb0422006c07b804100ea485c56d401b8d22002c87b826b0296042c0d2821100d21cfc003803d0a6e10e421d80272482006c91f404180161272009c691001618c439f80570e22004c11481d90b89004e02b86910016004c034807700f6052c085873f000e00f41b3808302ca015429b840b0081015e348800b002601a403b86570ed201548f1836680ab052c085873f000e0b1421d80750a6d004e085844100aa004c00482fa80ab1a4402a876908a20d9a02ac00b0172015c02a83c280af10dc220814b02161cfc00383bd06ce0594920853701fa2ed2005c23706fa1b4c34880e30bba484c370810b00ae195c3ef929f0ed2194491b80e72426002400586d301c608dc86483eb04b208bc06240578da6484c00480e3046e1b84388824d023643dc02b82dd010d046e37081ab0d220f54237811b02ef0e6c135411b8e7e001c90984310da61b840d592070d22046c0f98711049a0f5429881e102ee1adc30681e3055e08fe74390750532415a0f0c0670c0605da08dc6e10862481c08d8711049a078208dc6e10862481c36980e30bba484c3b4923703c2039e073824d0aee059418582fd25421ae408d42378da6088a117d11b21590786318873f0b8a0c340d2836726be07643ef929f0ed2478c376826c83b30d9c0f990f7046205fc1468b9f034229fa0bfcae7034231720bbc009001a038c1118177024e0bac2e891cd0562111c153861082ef088c0d282dd0dd60abc74380cd1db505d60b5844281731c440b5849c8133060c1b34075807a05ac03a865703e6063c04c4075888e098c01e816b017201a4236846f021602640cc87df093a176c9508075038a0cd416a90f90e7a080c3ea40bda3ce0d9a04cc0990ed102e601e816b00ce1f7c04cc711093900f60b5803d01724d8403385ad0fbe2b6c0c7809908f2016c03783668133003406a81f5248608240ac403d82d600f432b818f010701a413590f706ce06cc9e090e0807b05ac03480990296042c04185ad0fbe07cc0c78717007a111c11f848706ce009c05e8479001a0354921842702b21bac0ec403d8b5a01a429684530c0a006c23c84d500c2) (ReplayFast.packedGroup 6 0x6a40e4800d011a3b9414e8161047609aa01fc14f002100a61e281a302d604ac21b843f0e6e02a4014402b801a0b22008c00d03660d9c04f8195030a0bdc0458195084249040c2801100f2002c0da800d011a09ac0fd830880230044394803e802300ac0958010808f00341b34011801a0a0c00881b7008d004601581530392004403b807f001a15b4046803f02ca05e40ca935f23ce061492086eb00260c0417b804b011e1c7c028844700ba18449918201051d0176877871f001a023421d86a302ed01460f590ff051e4c8a025cf7920423e9483680d1040e1fe412a80f9209a043c3ae83f6807f003414183668063048403a911480570834008807f001a15b414181ab01b6014401f82bf0062012c9af802a80970da40cb8096807f146c0068283007e011e2208098807f01fc06d81ab00a2146c28e801100f600342b682830596065c0c281230602035a018c0db00fe06ac0288011001a15b401882cb04aa081c061403180220a0c01882dd005500c600680110ada01fc0c480db03560144141803f26be0da40cb82f31fde40e41b781f1006100fe0088283005500c61b4829105e63e340748fd48057003405e86ea8023070400882470756185a006c03f02d6027c01f804b04c64f440a78063024e02bc00681fd029a011c270400d811a012c1ae826300e2019401f81c903524d7c9e8814f0056195c006807d00c60274980865b026e498c0b28127023600c402e8447007a198406f867b210d012e03882e500c600fc0e4808d0096087405b865b01a60cbc04f8657015602bc8888ee2809700fc04980a10096024c03882e500c600fc0d4808d02d603340f8809f0cae02ac006404b813e028c01f8065052e06a40468121012601c41728063039202c405583a1001a053c15e80a70095028e01f8093014305ac1c5409380e2018c032808d00921bac131809f0cae02ac264407185ca097401f81a903920194046822700e21aec37c80f5031e06e4199837f060a0284113821b0bb6098c04940a192f606dc1a9409381ea1be40db809f0caa03ec31483eb026214da038c2270436176c01f81c9011a3e84131809f0ca9018e032801c80bb1bac32d832505ae422474e829920d1011653f8ac515ca0ba4573403f84ca01e4022809f007d01161038044807f00fc032801d01c500fe046804500c6110405a8065003a01740db80a305ca01c41d780cf007e01443c684e10356098c09b879d02fa056439f80ed01420d5c04940a181422c9c5a1883b1679018e06e8065003a017403180c90d6e098c09b80e305a60ec2071c2632221018e0228065007e01441d285a100c62b6c13a40dd808a019400e805d011a028c21f8447040e032401f83a504ba4662064c3b901920eba051c065008a007417281d304ae02dc21f82070356036c19780af00fe01441d78447014503361ac82b905f23942022c2e5008901960e082a70076033412480dd00220eac0e081d10356001c23680650f5d037606680110756027c099809f07e60142066c2e50199034e3328389031a0b7a066c1c102b90126133818d1666079c5a1400780f2027c17181c902ba01ec0e4815d02b2018404681ab041a002c9c780490ed2042c39f800704ea11b423784710046033424e86c303f20854096878903ed0336298852d091e0ce2024c1c9065a0b840ae815900c201ec13a84e108da11c43a18124803f007c0c981e680870414021808b0c4e05cc0248280802b065492180810306005491f409185fe0242065c47308de141a063c12f025238ba062ce4102723ce2058cc4f18461b9a052c0b101de2cca041c2a50105028e06483b8812f0bcc8114087958a068461c4083852a40e2039c16503fd01b605281ee80b30164188806d0252389a036cf971c720d247c5405989560f5c14c82551c6d013e7a28f4904aa3d0a00dc01b027204ec0274031808210ec0184043808607a2025c1f107c2437a00dc0dd0036067c0a28e2b1c4a0954713401b8082216c00d402b86be09dc93140178356058c90386270a6e010c9bb400d802e07b4015805907a2020c0e7812b00da027c0d281c1039205841d083a30b4a003423c804b087610ca036c1391eda0a647af4059811a005c03682f1025601cc0e0816b039200ac03a8067024244542d685a10992004c0d882e504c604dc5be81fd010e464404f805880e700ac0398224810f410412d906080db005c01580cd25163b441498ed71d6204e404f814c8057005c015806d040a0f42036c02b008b027c111402b808a3a2c04f802b034a08140694045813e00ac0d2808d02d633b400b81ed0c26020c883936d022e38b47248e95051600c4205843908760acc5fd843304423b0a018c12b039e14dc043860f0b4a0e82015c03100563a2a018c127011a027c00b8e77029a019c09082050c0607f42648e5f1ca6106c150842f1c5900ae0e4812b02d6091c04f81cf19da005c0f68613010605841d183a1086600342d28352803f064c5a14017802e0b041c883b3003e07b4676801b1c7e3a2c0b5809f011a10fc22082b32482386c644817b02b62cb40e481170349006e095806d023604f4093801a803f0d2406584411e39005e04f8017003e379c6d785d70089007e015801703da10dc22080a3003e04440b091251dba031c78e401f83da025c8838441087e1adc00f80308147))) (q (q (ReplayFast.packedGroup 6 0x197442e8279101642b413e82c3152230140e6400f800206ac08280f501b6003c3918aad18b60cac33b80790385003e06d8c388017000408283670002036c00781a7034a068429c810521ee02fc9af856d00360c7c008800b152e008c07980ad0ac609f454486ad0586045200dc001020a03d457240118342194c151813e801f000407a80db003643dc00e81a5187202fc9af80110ada003c62d401d820a036c026819d0023041407a801080370004082836680232abc1518a72801f0a8c2db92fb171d002e00e8a7703422e62000c09f000200340d2803d06c2027c000800d034a067404681b7013e000400681a5007a2b8400d8ae5230a43dc931800794fe02d417380450cba062c8994001807a0d9c046809f007a004403c8029024e02fc012935f000e003c118808700022ab454e8a91017603cc3ec8ae72156066415a4001801602fc093800f26be43dc04a81a1173e2f5c19180210332114401a8c5b0c4a0002010c08d180e09bc19180950a96057c0098c5d04f61da49498661051a15a43ee886b07b218cc31c820f0f2e0cf40b7823301c20364356802701da0aac010846b0d3d00a601e91708023027c01e8079068245c40db808d002e05f40208769002210ec21b828100520a9c0004011836e005c04881650a6e00cc23c80fd002207d2019c1b7011a005c0be800b02ca16942d686a30742019c0198441000101060db809102ca478c8f3843b088e03f412f403d813e00f404481a5007f00ec8ba403da1ee0234017806f04d500e604f800d05b500de19890de800b02340024035811a041a019c08d030d00a607a8168804f00440ab4025802608b2011c32903ad007687b810c8037460c0dc916e802f004c2834015802a029400440158dd6003408f803b0012027c1c7803b04c602bc3ff8eb2800b06f4002400f8ada00260068224800b004c02f802f02d6429c387808f008600bc0ee810502c63a5c01380750079000e01480130a0e077400089cb039e122c0b18425002d000600480690406030400780150ada0024034808d000a09a4000904f205e092c0c4804106e20a146fc879f0f461e9485e878b0f2207c47ef801b0fca209491380e71f320a6c03081bf003a01ec0018ed50046027c9dc4023847a008c092808523c6478411a401ba09e22d47ef400180120014034800103f60dc2000c009000a09a401a8285002a003c2b682f30036094c2538f8f00d202340f88fd70f8e0a6c0df801d000206ec10c826b004a07dc1b4847104e100060048015001e0014134856d05e60a14000401ba04a01041b882851bf200063d287910f9600040d082d0800b003c0048069000a0ab41a18261003607ec7d7401b802a15b4179913b050a49b43d2879103420002002c00f002a002403480330036408c0248fb922760a143cf87a30f4a1e8485e878b0f221f2c417804f1f2a01840288fdb0be200fc0019059075a4b0400e8d7b0072052c0858dbd059a17ac14d82a120a6039c30291950e6210e437885e70b6606b2001c037011a05b42df80e502b6000c00281db013608f48894051801207c4034404fa17a01a492c86ae80930024020c1fb00d1006e12a80090066003c00a856d00d202340fd81f11f62006c7ea913b05360a8414f879f01ce3e3485e88b5047a06fc03d803f0106010415d873123c101060048069037e0c3c4ac403f86de49b2007c009001e01a2019cf4f04aa3d6a00dc2550bde092c7d88fd50d9a489a00ac00900d20034112800f840603040a4813b056d002602480130082073c095800904060dcc16c800f04a2498a007c03b002608940b5812b0a0e047c007852d093e005498c8032802b1a840ea400f8026089400a8041039e04ac28384910a6e00fc065805903aa003a00ac165023e349a004c013044a006c009822504c6023401d8009002a100c0dc809f00a6195c080813b1ed900561158319009d002613181fb0012004c112803b03360234028804f1d7e3ea4094816d1f0229bc201821f037200547ff405182763ab404f91108013004c131822503f600ec12a80090102014409d80550b8e03da028c013044a00ec0cd808d009e3af47d3812902da3dfc5378403043e06e40808015813e195a004c225001200548c1404982d6004c024803d0406044c04f81a5023a04ec7ac82551ee10126009808d008e0124025805703260892025c16b0f3101260b5812b0026023485389cb0166478c12293a8808f023404790a7002645c201fc56d044e06ba019c049018e0312016c05b24c500660db8240802705ac04f81cf0032004c01690a701ea06a4046800d03ba00fc0e481c1024e059c015816526be01cc08d82af0dd601b200cc1c1002600b485380f502a200fc0d481c9011a019c00c85ad02d606c40e7829d013e03ec19e871f264607142f18d7b04e632142058135008d00b60b581a9011a00340ee81c90256073c016808f00e600aa016c02d26be00aa016c1a9013e00cc0098151007e0724093804b005a0534772820a805b00340d9803f03520704046802d024200c415780d48097004c01f81a903920704046804b017200b2025c06b07460e8441b85a1068900ce00981a90382049c35b80330235004e009803f040a0552014c43f039e05ac0144013801a07040e7803f035200ac9af91e7248210840c280130dd6110417b830300da) (ReplayFast.packedGroup 3 0x3a008c00300120054008819d0015005600480010e7e00bc2a68037003e0052008c0030022002401c9263037202d40ce80448023002487b800f8076460a001c0010e7e01e40d5820d008e003c0258002801f02340184003811a000a005c08d15c1001e015918480030004082800b001a001c87b9184800f000406d800b001a06940828361036e003c00080db001600340d2810501ea46140ce9263000e2b92007c08d0016000408280db001a03fc0d2400b811a002c00081050461002e00080db001e069c0d281a1001606ac29c810501ea0d9c18e8ac502fe2b3c57290f706d602fc9af90cd0c7629fc3b88119153a)) (q (ReplayFast.packedGroup 2 0x26000873f0006001403c8017041a041400390f701ea027c1129171033a498c00580b5088e02cc02240058012004c04f81a5000a00240098007005a45c2002c005007d0026000873f003200241a083670013000439f809f001a00640d2802d2305000e000873f042e027c000873f0006002400892f52682) (ReplayFast.packedGroup 0 0x50006000439f8079002e083407a8105000e002400687990211))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27980 : (runProg 6 (evenMask 217) (s27980,get4 s27980 0) p27980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h80 h84 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7702,(R u1 Z5 1)⟩,⟨(R u84 Z1031 84),Z4972,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1868,(R (R Z5651 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4071,Z7833,(R Z189 u72 72)⟩,⟨Z1310,Z5113,Z1310,Z1310⟩,⟨Z2152,Z5807,Z2152,Z2152⟩,⟨(R (R Z2866 u24 24) u40 40),Z6864,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨Z542,(R (R Z4243 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1489 93),Z5233,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,(R Z6036 u74 74),Z2286,Z2286⟩,⟨Z3158,Z7128,Z3158,Z3158⟩⟩,⟨⟨(R Z771 u80 80),Z4608,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6440,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7732,(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z5010,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1954 104),(R (R Z5699 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u84 Z2670 84),(R Z6748 u74 74),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z290,Z4122,Z290,Z290⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R Z2188 u74 74),Z5855,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u113 Z2921 113),Z6883,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,Z4364,Z562,Z562⟩,⟨(R u29 Z1505 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,Z7165,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4691,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6541,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z7760,(R u65 Z67 65)⟩,⟨Z1166,(R (R Z5051 u60 60) u124 124),Z1166,Z1166⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5735 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2754,Z6777,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1412,Z5160,Z1412,Z1412⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩,⟨⟨Z580,Z4475,Z580,Z580⟩,⟨Z1552,(R (R Z5310 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u45 Z2333 45),(R Z6224 u74 74),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3266,(R Z7217 u74 74),Z3266,Z3266⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4724 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1810 103),(R (R Z5585 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,Z7788,(R u65 Z116 65)⟩,⟨(R u88 Z1236 88),Z5088,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u104 Z2067 104),(R (R Z5758 u60 60) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2796,Z6836,Z2796,Z2796⟩⟩,⟨⟨Z476,Z4198,Z476,Z476⟩,⟨Z1451,(R (R Z5187 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2246,Z5996,Z2246,Z2246⟩,⟨Z3038,Z7027,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4542 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5463,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6358,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3305,(R Z7263 u74 74),Z3305,Z3305⟩⟩,⟨⟨(R u84 Z970 84),Z4923,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1847,(R (R Z5614 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6648,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7613,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,Z7713,(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),Z4977,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5661,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),Z6706,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4083,Z7840,(R u65 Z227 65)⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨Z2159,(R (R Z5811 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u88 Z2875 88),Z6868,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5243,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2293 u124 124),Z6084,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3180,Z7134,Z3180,Z3180⟩⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u40 40),Z6500,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3359,Z7352,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7738,(R u1 Z37 1)⟩,⟨Z1120,(R (R Z5018 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u104 Z1963 104),Z5704,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2713 113),(R Z6757 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4131,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2199,(R (R Z5861 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z6896,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4378,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1509 29),Z5283,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),(R Z6172 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3233,Z7170,Z3233,Z3233⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4699 u60 60) u124 124),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1763,Z5554,Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z7513,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z7765,Z88⟩,⟨(R Z1172 u24 24),(R (R Z5055 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z5740 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2769,Z6801,Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4175,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1419,Z5172,Z1419,Z1419⟩,⟨Z2230,(R Z5964 u74 74),Z2230,Z2230⟩,⟨(R Z2995 u124 124),Z6995,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4503 u60 60) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1556 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z6232 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3273,(R Z7242 u74 74),Z3273,Z3273⟩⟩,⟨⟨(R u84 Z923 84),Z4731,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,Z5594,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3582,Z7558,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7794,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5096,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u45 Z2084 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6842,Z2822,Z2822⟩⟩,⟨⟨Z483,Z4210,Z483,Z483⟩,⟨(R u29 Z1470 29),Z5192,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨(R Z3047 u124 124),Z7031,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4550,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5475,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z6382,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3312 u124 124),(R Z7275 u74 74),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4933,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u104 Z1851 104),Z5623,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2575,Z6660,Z2575,Z2575⟩,⟨Z3649,Z7626,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7718,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨Z2626,Z6712,Z2626,Z2626⟩⟩,⟨⟨Z247,Z4099,Z7844,Z247⟩,⟨Z1355,(R (R Z5124 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2174,(R (R Z5840 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u104 Z2880 104),Z6873,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z551,Z4330,Z551,Z551⟩,⟨(R u93 Z1497 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),(R Z6104 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,Z7142,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4663 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨Z2473,Z6516,Z2473,Z2473⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3797,Z7749,(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),Z5037,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1968,(R (R Z5714 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2734,(R Z6763 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z298,Z4147,Z298,Z298⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨Z2212,(R (R Z5866 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2965,(R Z6912 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z571 16),Z4427,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1529 93),Z5296,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),(R Z6193 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R Z7179 u74 74),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5572,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7524,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,Z7777,(R u1 Z92 1)⟩,⟨(R u88 Z1181 88),Z5062,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2022 103),(R (R Z5744 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2781,Z6809,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4180 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5176,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2237,Z5976,Z2237,Z2237⟩,⟨Z2999,Z7004,Z2999,Z2999⟩⟩,⟨⟨Z601,Z4518,Z601,Z601⟩,⟨(R u29 Z1566 29),Z5439,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6260,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3280,(R Z7251 u74 74),Z3280,Z3280⟩⟩,⟨⟨Z934,Z4910,Z934,Z934⟩,⟨Z1828,Z5602,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6598,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3594,Z7566,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7819,Z141⟩,⟨(R u93 Z1281 93),Z5103,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5784,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z6847,Z2835,Z2835⟩⟩,⟨⟨Z519,Z4219,Z519,Z519⟩,⟨(R u29 Z1474 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6016,Z2269,Z2269⟩,⟨Z3051,Z7036,Z3051,Z3051⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4579 u60 60) u124 124),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1628 u24 24),Z5489,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6408,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,(R Z7282 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4952,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u104 Z1856 104),(R (R Z5640 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2579 49),Z6672,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3654,Z7691,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7725,(R u65 Z27 65)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨(R Z1948 u40 40),Z5694,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6729,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z267,(R (R Z4111 u60 60) u124 124),Z7851,Z267⟩,⟨(R Z1359 u74 74),Z5131,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z5847 u60 60) u124 124),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u104 (R u88 Z2885 88) 104),Z6877,(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩,⟨⟨Z558,Z4347,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5264,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3200,Z7155,Z3200,Z3200⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4679,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6528,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z7377,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7753,(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z5045,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5722 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2746,Z6770,Z2746,Z2746⟩⟩,⟨⟨(R u8 Z308 8),Z4152,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1408,Z5155,Z1408,Z1408⟩,⟨Z2218,(R (R Z5870 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2978,Z6964,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4459 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1533 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,(R Z6214 u74 74),Z2329,Z2329⟩,⟨Z3260,(R Z7186 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z883,(R (R Z4712 u60 60) u124 124),Z883,Z883⟩,⟨(R u103 Z1796 103),Z5579,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6566,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,Z7532,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,Z7781,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5069,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5748,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2785,Z6830,Z2785,Z2785⟩⟩,⟨⟨Z465,Z4186,Z465,Z465⟩,⟨(R u84 Z1444 84),Z5181,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨(R Z3022 u60 60),Z7018,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4536,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z6280,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3294,(R Z7256 u74 74),Z3294,Z3294⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4918 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1838,Z5606,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z7596,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,Z4055,Z7823,Z176⟩,⟨(R u93 Z1293 93),Z5108,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R Z5799 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2845,Z6853,Z2845,Z2845⟩⟩,⟨⟨Z533,Z4235,Z533,Z533⟩,⟨(R u93 Z1485 93),Z5226,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2277,Z6022,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7106,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,Z4599,Z724,Z724⟩,⟨Z1645,Z5499,Z1645,Z1645⟩,⟨(R u109 Z2420 109),Z6428,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R Z7292 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4965,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1860,Z5646,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6678,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3674,Z7696,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7703,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4974,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4074,Z7834,(R u1 Z195 1)⟩,⟨Z1311,Z5114,Z1311,Z1311⟩,⟨Z2156,(R (R Z5808 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2868,Z6865,Z2868,Z2868⟩⟩,⟨⟨Z543,(R (R Z4244 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1490 93),Z5234,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2289 u124 124),Z6052,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3169,Z7130,Z3169,Z3169⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4610 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3351,Z7346,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7734,(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z5011,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R Z2675 u124 124),(R Z6753 u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,Z4123,Z291,Z291⟩,⟨Z1370,Z5138,Z1370,Z1370⟩,⟨Z2189,(R (R Z5857 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6891,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,Z4366,Z563,Z563⟩,⟨(R u29 Z1506 29),Z5280,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6166,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z7166,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4694,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1760,Z5541,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6542,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7395,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7761,(R u65 Z68 65)⟩,⟨Z1167,Z5052,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5736,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2757,Z6778,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z4170,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1413,Z5161,Z1413,Z1413⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨Z2992,Z6991,Z2992,Z2992⟩⟩,⟨⟨Z581,Z4499,Z581,Z581⟩,⟨Z1553,(R (R Z5311 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z6228 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,(R Z7238 u74 74),Z3267,Z3267⟩⟩,⟨⟨Z908,(R (R Z4726 u60 60) u124 124),Z908,Z908⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z7547,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,Z7789,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5090,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u104 Z2068 104),Z5769,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2810 u39 39),Z6838,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,Z4202,Z478,Z478⟩,⟨(R u84 Z1453 84),Z5188,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨Z3043,Z7028,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4543 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z5468,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6360,Z2382,Z2382⟩,⟨Z3306,(R Z7264 u74 74),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z971 84),Z4924,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1848,Z5620,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6652,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7618,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7715,(R u65 Z20 65)⟩,⟨(R u84 Z1039 84),Z4978,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5666,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),Z6708,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,Z7841,(R u65 Z232 65)⟩,⟨Z1327,Z5120,Z1327,Z1327⟩,⟨Z2164,Z5813,Z2164,Z2164⟩,⟨(R u104 (R u88 Z2876 88) 104),Z6869,(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩,⟨⟨Z547,Z4251,Z547,Z547⟩,⟨(R u93 Z1494 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2294 u124 124),Z6089,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3181,Z7138,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z778 16),Z4619,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2466 104),Z6508,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7739,(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),Z5024,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1964 104),(R (R Z5705 u60 60) u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2714 113),(R Z6758 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4134,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1386,Z5144,Z1386,Z1386⟩,⟨Z2209,(R (R Z5863 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2942,(R Z6907 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨(R u29 Z1510 29),Z5293,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),(R Z6180 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3234,Z7171,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4700 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1765,(R (R Z5569 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7515,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3849,Z7767,(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z5056,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2016 103),Z5741,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,Z6804,Z2774,Z2774⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4176,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1425,Z5173,Z1425,Z1425⟩,⟨Z2231,Z5966,Z2231,Z2231⟩,⟨(R Z2996 u124 124),Z6997,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z585,(R (R Z4504 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1557 29),Z5432,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6244,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3274,(R Z7243 u74 74),Z3274,Z3274⟩⟩,⟨⟨(R u84 Z924 84),Z4904,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,(R (R Z5595 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6589,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3585,Z7559,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7795,(R u65 Z128 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5097,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z2095 45),Z5781,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2827 103),Z6843,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z485,Z4211,Z485,Z485⟩,⟨(R u29 Z1471 29),Z5213,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2255,Z6010,Z2255,Z2255⟩,⟨(R Z3048 u124 124),Z7032,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨(R u93 Z1595 93),Z5476,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z6390,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3313 u124 124),(R Z7276 u74 74),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4934 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1852,Z5633,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,Z7632,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,Z7720,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u40 40),Z5678,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2628,Z6720,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z261 8),Z4103,Z7845,(R u8 Z261 8)⟩,⟨(R Z1356 u74 74),Z5125,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2176,Z5841,Z2176,Z2176⟩,⟨(R u88 Z2881 88),Z6874,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z555,Z4334,Z555,Z555⟩,⟨(R u93 Z1498 93),Z5259,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z6120,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3196,Z7144,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4664 u60 60) u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨(R u104 Z2475 104),Z6520,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3427,Z7360,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7750,(R u1 Z42 1)⟩,⟨(R u88 Z1134 88),(R (R Z5039 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨Z2737,Z6766,Z2737,Z2737⟩⟩,⟨⟨(R Z299 u72 72),Z4148,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1402,Z5148,Z1402,Z1402⟩,⟨Z2213,(R (R Z5867 u60 60) u124 124),Z2213,Z2213⟩,⟨(R Z2967 u60 60),Z6930,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4444,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1530 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),(R Z6200 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,(R Z7181 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5574 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),Z6557,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z7525,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,Z7778,(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),Z5064,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2029 103),Z5745,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2782,Z6813,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z5177,Z1440,Z1440⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3011,Z7008,Z3011,Z3011⟩⟩,⟨⟨Z611,Z4519,Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3284,(R Z7252 u74 74),Z3284,Z3284⟩⟩,⟨⟨Z936,Z4911,Z936,Z936⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6600,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3596,Z7587,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3886,Z7820,(R u8 Z159 8)⟩,⟨(R u93 Z1286 93),Z5104,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6849,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4227,Z522,Z522⟩,⟨(R u29 Z1477 29),Z5220,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z6017,Z2272,Z2272⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7067,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4580 u60 60) u124 124),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,(R Z7284 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4962,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u104 Z1857 104),Z5643,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3656,Z7692,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7726,(R u65 Z28 65)⟩,⟨Z1102,Z5007,Z1102,Z1102⟩,⟨Z1949,(R (R Z5695 u60 60) u124 124),Z1949,Z1949⟩,⟨(R (R Z2653 u20 20) u60 60),Z6743,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z272,(R (R Z4112 u60 60) u124 124),Z7852,Z272⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R Z2185 u74 74),(R (R Z5850 u60 60) u124 124),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u104 (R u88 Z2886 88) 104),Z6880,(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩,⟨⟨Z559,Z4356,Z559,Z559⟩,⟨(R u29 Z1502 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,Z7157,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4683 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1749,Z5535,Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z6532,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,Z7381,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7754,(R u65 Z62 65)⟩,⟨Z1146,Z5047,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5723,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2748,Z6772,Z2748,Z2748⟩⟩,⟨⟨Z340,Z4154,Z340,Z340⟩,⟨Z1409,Z5156,Z1409,Z1409⟩,⟨Z2219,Z5871,Z2219,Z2219⟩,⟨Z2979,Z6965,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4460 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1534 93),Z5305,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),(R Z6216 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,(R Z7187 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R Z904 u20 20),Z4716,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1800,Z5580,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6568,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z7533,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,Z7782,(R u1 Z103 1)⟩,⟨(R u88 Z1229 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5750 u60 60) u124 124),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2786,Z6832,Z2786,Z2786⟩⟩,⟨⟨Z471,Z4187,Z471,Z471⟩,⟨Z1445,Z5183,Z1445,Z1445⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R Z3023 u60 60),Z7020,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4538,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6284,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3298,(R Z7258 u74 74),Z3298,Z3298⟩⟩,⟨⟨(R Z959 u20 20),Z4919,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1840 u40 40),Z5607,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2553 113),Z6636,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7598,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4056,Z7825,(R u84 Z181 84)⟩,⟨Z1304,Z5110,Z1304,Z1304⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z2851,Z6854,Z2851,Z2851⟩⟩,⟨⟨Z536,Z4236,Z536,Z536⟩,⟨(R u93 Z1486 93),Z5228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7118,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),Z4602,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u88 Z1647 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4967,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u104 Z1861 104),(R (R Z5647 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7698,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3712,Z7704,(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4975,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5658,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),Z6700,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4075,Z7835,(R u65 Z221 65)⟩,⟨Z1321,Z5116,Z1321,Z1321⟩,⟨Z2157,Z5809,Z2157,Z2157⟩,⟨(R u104 Z2869 104),Z6866,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z544,Z4247,Z544,Z544⟩,⟨(R u93 Z1491 93),Z5236,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),Z6080,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3170,Z7131,Z3170,Z3170⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4611 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2442 16),Z6448,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3352,Z7347,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7735,Z35⟩,⟨(R Z1118 u24 24),Z5014,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1961 104),Z5701,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2682 49),(R Z6754 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4124,Z292,Z292⟩,⟨Z1375,Z5139,Z1375,Z1375⟩,⟨Z2197,Z5859,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6894,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4367,Z564,Z564⟩,⟨(R u29 Z1507 29),Z5281,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6168,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7167,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z793 16),Z4696,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1761,Z5544,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6543,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,Z7397,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7762,(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),Z5053,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5738,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2762,Z6795,Z2762,Z2762⟩⟩,⟨⟨(R Z347 u72 72),Z4172,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1414,(R (R Z5162 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2225,Z5960,Z2225,Z2225⟩,⟨(R Z2993 u124 124),Z6992,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4500,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),(R Z6229 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3268,(R Z7239 u74 74),Z3268,Z3268⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4727 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7551,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,Z7790,(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5093,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u104 Z2070 104),(R (R Z5771 u60 60) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2815,Z6839,Z2815,Z2815⟩⟩,⟨⟨Z480,Z4203,Z480,Z480⟩,⟨(R u84 Z1456 84),(R (R Z5190 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2249,Z6004,Z2249,Z2249⟩,⟨Z3044,Z7029,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4544 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),Z5469,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3310,(R Z7272 u74 74),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z972 84),Z4926,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u104 Z1849 104),Z5621,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2558 113),Z6654,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,Z7624,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7716,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5667,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6709,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4087,Z7842,(R u65 Z233 65)⟩,⟨Z1329,Z5122,Z1329,Z1329⟩,⟨Z2165,(R (R Z5814 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u104 Z2878 104),Z6871,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨(R u93 Z1495 93),Z5247,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z6093,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,Z7139,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4659,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5518 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2469 104),Z6512,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3392,Z7355,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7740,(R u1 Z39 1)⟩,⟨(R u88 Z1124 88),(R (R Z5026 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u104 Z1965 104),(R (R Z5706 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2720 113),(R Z6759 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4139,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1389,(R (R Z5145 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z2946,(R Z6908 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z568,Z4408,Z568,Z568⟩,⟨(R u93 Z1527 93),Z5294,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R Z6184 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3235,(R Z7177 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4702,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,Z5570,Z1773,Z1773⟩,⟨(R u113 Z2512 113),Z6550,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7521,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3850,Z7768,(R u1 Z90 1)⟩,⟨(R u88 Z1178 88),Z5059,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2019 103),Z5742,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6805,Z2778,Z2778⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4178 u60 60) u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5174,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨Z2997,Z7002,Z2997,Z2997⟩⟩,⟨⟨Z599,Z4511,Z599,Z599⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6252,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3278,(R Z7248 u74 74),Z3278,Z3278⟩⟩,⟨⟨Z926,Z4906,Z926,Z926⟩,⟨Z1826,Z5599,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z7560,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7796,(R u65 Z129 65)⟩,⟨Z1254,Z5098,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5782,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2830 103),Z6845,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,Z4212,Z512,Z512⟩,⟨(R u29 Z1472 29),Z5217,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨(R Z3049 u124 124),Z7034,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4567,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1606,(R (R Z5478 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z6392,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3315 u124 124),(R Z7278 u74 74),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4935,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1853,(R (R Z5635 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3652,Z7688,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,Z7721,(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u40 40),Z5688,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6725,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4107,Z7846,(R u8 Z262 8)⟩,⟨(R Z1357 u74 74),Z5127,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2179,Z5843,Z2179,Z2179⟩,⟨(R u104 (R u88 Z2882 88) 104),Z6875,(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩,⟨⟨Z556,Z4336,Z556,Z556⟩,⟨(R u93 Z1499 93),Z5261,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2305 45),Z6128,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3198,Z7152,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z783 16),Z4667,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u104 Z2478 104),Z6522,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,Z7751,(R u1 Z43 1)⟩,⟨(R u88 Z1135 88),Z5040,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨Z2743,Z6768,Z2743,Z2743⟩⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,⟨Z1406,Z5150,Z1406,Z1406⟩,⟨Z2215,Z5868,Z2215,Z2215⟩,⟨(R Z2970 u60 60),Z6954,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z573,Z4447,Z573,Z573⟩,⟨(R u93 Z1531 93),Z5301,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R Z6208 u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3245,(R Z7182 u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4710 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z7526,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,Z7779,(R u1 Z100 1)⟩,⟨Z1190,Z5066,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5746,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2783,Z6817,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4183,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z5179,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2239,Z5980,Z2239,Z2239⟩,⟨Z3018,Z7016,Z3018,Z3018⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4527,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u29 Z1568 29),Z5441,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),Z6274,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3292,(R Z7253 u74 74),Z3292,Z3292⟩⟩,⟨⟨Z953,Z4916,Z953,Z953⟩,⟨Z1833,Z5604,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6630,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,Z7590,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4051,Z7821,(R Z165 u20 20)⟩,⟨(R u93 Z1287 93),Z5105,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨Z525,Z4231,Z525,Z525⟩,⟨(R u29 Z1483 29),Z5222,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z6018,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7090,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4587,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u88 Z1641 88),Z5493,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2412 109),Z6416,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3320,(R Z7285 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4963 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1858,(R (R Z5644 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,Z7694,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,Z7729,(R u65 Z29 65)⟩,⟨Z1113,Z5008,Z1113,Z1113⟩,⟨(R Z1950 u40 40),Z5696,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6745,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z281,Z4115,Z281,Z281⟩,⟨Z1362,(R (R Z5135 u60 60) u124 124),Z1362,Z1362⟩,⟨(R Z2186 u74 74),Z5852,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u49 Z2895 49),Z6881,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z560,(R (R Z4358 u60 60) u124 124),Z560,Z560⟩,⟨(R u29 Z1503 29),Z5266,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,Z7158,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4684 u60 60) u124 124),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨(R u49 Z2496 49),Z6534,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,Z7386,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,Z7757,(R u65 Z64 65)⟩,⟨Z1148,(R (R Z5048 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5724,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2749,Z6773,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z341 103),Z4155,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1410,Z5158,Z1410,Z1410⟩,⟨Z2220,(R (R Z5872 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2989,Z6982,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z578 16),Z4463,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1535 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z6220 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,(R Z7205 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4722 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z5581 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),Z6574,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3538,Z7534,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z7785,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5071,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5751 u60 60) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨Z472,Z4194,Z472,Z472⟩,⟨(R u84 Z1447 84),(R (R Z5184 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R Z3024 u60 60),Z7022,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4539,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2363 109),Z6288,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3299,(R Z7259 u74 74),Z3299,Z3299⟩⟩,⟨⟨(R Z960 u20 20),Z4920,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u104 Z1845 104),Z5610,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2554 113),Z6640,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z182,Z4063,Z7829,Z182⟩,⟨Z1307,Z5111,Z1307,Z1307⟩,⟨Z2150,Z5801,Z2150,Z2150⟩,⟨(R (R Z2863 u24 24) u40 40),Z6855,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨Z539,Z4239,Z539,Z539⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2281,Z6026,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7125,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z750,Z4603,Z750,Z750⟩,⟨(R u88 Z1650 88),Z5501,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6432,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3335,Z7331,Z3335,Z3335⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4968,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u104 Z1862 104),Z5648,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2602 113),Z6682,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,Z7699,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7712,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4976 u60 60) u124 124),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1906 109),(R (R Z5660 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4079,Z7837,(R u65 Z226 65)⟩,⟨Z1322,Z5117,Z1322,Z1322⟩,⟨Z2158,Z5810,Z2158,Z2158⟩,⟨Z2871,Z6867,Z2871,Z2871⟩⟩,⟨⟨Z545,Z4248,Z545,Z545⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2292 u124 124),Z6082,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3171,Z7132,Z3171,Z3171⟩⟩,⟨⟨(R Z774 u80 80),Z4615,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),Z6496,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3357,Z7351,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7736,(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),Z5017,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1962 104),(R (R Z5702 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2708 113),(R Z6755 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨Z2198,(R (R Z5860 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6895,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4375,Z565,Z565⟩,⟨(R u29 Z1508 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),(R Z6170 u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3216,Z7169,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4698 u60 60) u124 124),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1762,Z5552,Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6544,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z7512,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3843,Z7763,(R Z87 u74 74)⟩,⟨(R Z1170 u24 24),(R (R Z5054 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5739,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2768,Z6800,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z354 8),Z4174,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1416,Z5163,Z1416,Z1416⟩,⟨Z2229,(R Z5962 u74 74),Z2229,Z2229⟩,⟨(R Z2994 u124 124),Z6994,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4502 u60 60) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R Z6230 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3272,(R Z7241 u74 74),Z3272,Z3272⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4728 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,Z5593,Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6584,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3581,Z7552,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7793,(R u65 Z126 65)⟩,⟨(R u88 Z1242 88),Z5095,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z5776 u60 60) u124 124),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u103 Z2821 103),Z6841,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z482,Z4207,Z482,Z482⟩,⟨(R u29 Z1468 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2251,Z6006,Z2251,Z2251⟩,⟨(R Z3046 u124 124),Z7030,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4547,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6381,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3311 u124 124),(R Z7273 u74 74),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z988,Z4928,Z988,Z988⟩,⟨(R u104 Z1850 104),(R (R Z5622 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2574,Z6656,Z2574,Z2574⟩,⟨Z3644,Z7625,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7717,(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),Z4981,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,(R (R Z5669 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6710,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4095,Z7843,Z244⟩,⟨(R Z1354 u74 74),Z5123,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2170,Z5816,Z2170,Z2170⟩,⟨(R u88 Z2879 88),Z6872,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z550,Z4327,Z550,Z550⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6100,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,Z7140,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4662 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2472 104),Z6514,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3393,Z7356,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7748,(R u1 Z40 1)⟩,⟨(R u88 Z1125 88),Z5027,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u104 Z1966 104),Z5712,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2731,(R Z6762 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u72 72),Z4146,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨Z2953,(R Z6910 u74 74),Z2953,Z2953⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4411 u60 60) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),(R Z6192 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z7178 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5571,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7522,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,Z7776,(R u1 Z91 1)⟩,⟨(R u88 Z1180 88),Z5060,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2021 103),Z5743,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,Z6807,Z2780,Z2780⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),(R (R Z4179 u60 60) u124 124),(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5175 u60 60) u124 124),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7003,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z600,Z4515,Z600,Z600⟩,⟨(R u29 Z1565 29),Z5438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6256,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3279,(R Z7250 u74 74),Z3279,Z3279⟩⟩,⟨⟨Z927,Z4907,Z927,Z927⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z7563,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7818,(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2833 103),Z6846,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨(R u29 Z1473 29),Z5218,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2265 u60 60),Z6014,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3050 u124 124),Z7035,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4578 u60 60) u124 124),Z696,Z696⟩,⟨(R u16 Z1625 16),Z5480,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2409 109),Z6400,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3316 u124 124),(R Z7281 u74 74),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4936,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u104 Z1855 104),Z5638,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2578 49),Z6670,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3653,Z7690,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,Z7722,(R u65 Z26 65)⟩,⟨Z1091,Z5002,Z1091,Z1091⟩,⟨(R Z1947 u40 40),(R (R Z5690 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2651 u20 20),Z6726,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4110 u60 60) u124 124),Z7847,(R u8 Z263 8)⟩,⟨(R Z1358 u74 74),Z5129,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2183,(R (R Z5844 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u104 Z2883 104),Z6876,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z557,Z4343,Z557,Z557⟩,⟨Z1500,Z5263,Z1500,Z1500⟩,⟨(R u45 Z2308 45),Z6148,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3199,Z7153,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4675,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1736,(R (R Z5529 u60 60) u124 124),Z1736,Z1736⟩,⟨(R Z2484 u80 80),Z6524,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3452,Z7364,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7752,(R u1 Z44 1)⟩,⟨(R u88 Z1136 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5720,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2745,Z6769,Z2745,Z2745⟩⟩,⟨⟨(R u8 Z302 8),Z4151,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1407,(R (R Z5154 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2217,(R (R Z5869 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2972 u60 60),Z6961,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z574,(R (R Z4458 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1532 93),Z5303,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),(R Z6212 u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,(R Z7183 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4711 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5578 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z6565,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7530,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,Z7780,(R u1 Z101 1)⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5747 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2784,Z6829,Z2784,Z2784⟩⟩,⟨⟨(R Z455 u74 74),Z4184,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1442,(R (R Z5180 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨(R Z3021 u60 60),Z7017,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4534,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u29 Z1569 29),Z5443,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),Z6276,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3293,(R Z7255 u74 74),Z3293,Z3293⟩⟩,⟨⟨Z954,Z4917,Z954,Z954⟩,⟨Z1834,(R (R Z5605 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7591,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4052,Z7822,(R u84 Z175 84)⟩,⟨(R u93 Z1292 93),Z5106,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5797,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2842,Z6851,Z2842,Z2842⟩⟩,⟨⟨Z531,Z4234,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5223,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2275,Z6020,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7094,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),Z4595,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1643 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6424,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3325,(R Z7290 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1024 84),Z4964,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6677,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,Z7695,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,Z7731,(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5009 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u104 Z1951 104),Z5698,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u84 Z2667 84),Z6747,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z282,Z4119,Z282,Z282⟩,⟨Z1368,Z5136,Z1368,Z1368⟩,⟨(R Z2187 u74 74),(R (R Z5854 u60 60) u124 124),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2916,Z6882,Z2916,Z2916⟩⟩,⟨⟨Z561,(R (R Z4359 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1504 29),Z5267,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z7164,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z790 16),Z4687,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1756,(R (R Z5539 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z7387,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7758,(R u65 Z65 65)⟩,⟨Z1161,Z5049,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5733,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2750,Z6774,Z2750,Z2750⟩⟩,⟨⟨Z343,Z4163,Z343,Z343⟩,⟨Z1411,Z5159,Z1411,Z1411⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨Z2990,Z6983,Z2990,Z2990⟩⟩,⟨⟨Z579,Z4467,Z579,Z579⟩,⟨(R u93 Z1536 93),Z5308,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),(R Z6222 u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,(R Z7206 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4723 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z5584 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6576,Z2522,Z2522⟩,⟨Z3540,Z7538,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,Z7786,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5072,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5752,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2792,Z6834,Z2792,Z2792⟩⟩,⟨⟨Z475,Z4195,Z475,Z475⟩,⟨(R u84 Z1450 84),Z5185,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2244,Z5994,Z2244,Z2244⟩,⟨Z3037,Z7023,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4540,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),Z6292,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3300,(R Z7260 u74 74),Z3300,Z3300⟩⟩,⟨⟨(R u84 Z967 84),Z4922,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1846,Z5612,Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z6641,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7612,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4070,Z7831,(R u84 Z187 84)⟩,⟨Z1309,(R (R Z5112 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2151,(R (R Z5804 u60 60) u124 124),Z2151,Z2151⟩,⟨(R (R Z2864 u24 24) u40 40),Z6863,(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨Z541,(R (R Z4242 u60 60) u124 124),Z541,Z541⟩,⟨(R u93 Z1488 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2283,Z6028,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7127,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z767,Z4604,Z767,Z767⟩,⟨(R Z1655 u80 80),Z5502,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6436,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3337,Z7343,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1030 84),Z4969,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u104 Z1863 104),(R (R Z5650 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2603 113),Z6688,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3707,Z7700,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27980 ok27980)
