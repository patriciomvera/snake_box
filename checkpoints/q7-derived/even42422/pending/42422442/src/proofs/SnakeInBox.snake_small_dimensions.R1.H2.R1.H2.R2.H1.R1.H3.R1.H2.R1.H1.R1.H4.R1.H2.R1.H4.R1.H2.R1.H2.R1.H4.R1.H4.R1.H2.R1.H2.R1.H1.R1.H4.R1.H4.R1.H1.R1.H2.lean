import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s28414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 10469343260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 117659958689846) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 140747018862606) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362330144976) (lf 135251071254566) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 83418980840614172431630340) (lf 1597486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 954873077803057192) (lf 1548443) (lf 1548443)) (node (lf 15101272277) (lf 1044926383417786406) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 9445705833427346587684) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462613) (lf 900803493189976088) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412634141899923931268) (lf 918834384642424878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 70925010280529) (lf 7969876220142187741192) (lf 70925010280529) (lf 70925010280529)) (node (lf 3490079) (lf 9445831958406169002064) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 819740898383806492) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132676) (lf 1144030862041055296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 9445804900524521013262) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 1143997876692082712) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1008893184392560670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1107970730417373204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403389523623988) (lf 127556637229126) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7822230220957885309074) (lf 918844288233209928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685050012) (lf 117653515911212) (lf 12685050012) (lf 12685050012)) (node (lf 778267) (lf 1071971068778758224) (lf 778267) (lf 778267)) (node (lf 2105473) (lf 8707755006783841157158) (lf 2105473) (lf 2105473))) (node (node (lf 237595) (lf 1143997876691910680) (lf 237595) (lf 237595)) (node (lf 57729259987013) (lf 13422362670) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564942040) (lf 8707836055084459556872) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408175))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 9371909845535072895004) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423588385046542) (lf 117661435084876) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040943787) (lf 9445705824631253565460) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 954849988058832926) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 9371909846634584522782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 13288128539) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 130857453863016) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 1008923975214694486) (lf 100615985504407) (lf 100615985504407)) (node (lf 1441187619047702584) (lf 12214255660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 7896125281440327368728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 108861046964236) (lf 1876163) (lf 1876163)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 900806791724892190) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712329) (lf 747682759421771784) (lf 1712329) (lf 1712329)) (node (lf 139654017663206) (lf 108862657576996) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1712269) (lf 109962102112300) (lf 1712269) (lf 1712269)) (node (lf 12416622745) (lf 963869282075574312) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 16510050422) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985305) (lf 8707610890496253411364) (lf 17248985305) (lf 17248985305))) (node (node (lf 1253401) (lf 7895909108658213191704) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1144026463994478636) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 8781388844198808289288) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 9445669823322025230406) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 7895918118056491204636) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 117659824472116) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 8560172032700990390284) (lf 7315693637) (lf 7315693637)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 900805692213280796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 918844280247222336) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 8707601871202370748430) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 711652308504789016) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 698139315632504846) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896979) (lf 118759604551736) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 1008918473160097832) (lf 1564827) (lf 1564827)) (node (lf 14564368537) (lf 936856480001851419) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007063) (lf 810731499300421656) (lf 119309428007063) (lf 119309428007063)) (node (lf 5839069255) (lf 12214255662) (lf 5839069255) (lf 5839069255)) (node (lf 12987084341976450695248) (lf 9445615746041636225032) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227941) (lf 9445804952201567518828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 954848888547180572) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854107422429315212) (lf 15033172032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282128667113555558440) (lf 107762072190996) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 900827138327379996) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107957927) (lf 7822320294045380313118) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 1044920335768289302) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 140750776959046) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044108140563) (lf 13422362691) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592287) (lf 819754091852234796) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 8560262118987189125158) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 13690830894) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 8781695088973470040072) (lf 843877) (lf 843877)) (lf 3522863))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 810734797835272222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 1639370194860933196) (lf 118757322850326) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3154370575) (lf 10940039198) (lf 3154370575) (lf 3154370575)) (node (lf 31339772813337) (lf 3087368232) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 13959913552) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 130857722298476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782161559) (lf 1144031966183538774) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441222253865320504) (lf 116553870213164) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 10551960965571011592206) (lf 9371900836136794882072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 119310502125765) (lf 918833285130879028) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 130851279847436) (lf 1892547) (lf 1892547)) (lf 3506491))) (node (node (node (lf 13355786375) (lf 3277175) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 1008893184392396830) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933395) (lf 936833943771676680) (lf 5704933395) (lf 5704933395)) (node (lf 16040927441) (lf 129753378816036) (lf 16040927441) (lf 16040927441))) (node (node (lf 82814444134824463330082835) (lf 123156241842220) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499755) (lf 100059853537320) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 17180917883) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443449529) (lf 8707691955289546227748) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759301641) (lf 711652307095502872) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926090784102505085681668) (lf 14362001452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778271) (lf 7969741112153366380552) (lf 778271) (lf 778271)) (node (lf 3490073) (lf 9445777909713082318918) (lf 3490073) (lf 3490073))) (node (node (lf 1400995) (lf 85764994301980) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 900819985864589366) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 8560226075896518934540) (lf 6778560549) (lf 6778560549)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 10469359644) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551661581) (lf 1144024264971190336) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 8560117990604973473806) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 83567380529176) (lf 110511187370117) (lf 110511187370117)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 972862741193359374) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 112155286855744) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 1008923970718318632) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1098986071620747332) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 9445840941416167948324) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119309428007049) (lf 10200907800) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035945575462789314) (lf 116553870213166) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141302345490649) (lf 8707754990291166740488) (lf 141302345490649) (lf 141302345490649)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 7449747527) (lf 7896161336625625464904) (lf 7449747527) (lf 7449747527)) (node (lf 15638257865) (lf 135249863294996) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797121270128132100) (lf 10940022812) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 7822338308443889827870) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 11006861348) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 130855843250256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327059) (lf 963882476215304259) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341879) (lf 1008905279020367916) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 6789032397843495747592) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8781713119864653971494) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 963853888912883736) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933703852101) (lf 1144030862041055278) (lf 48933703852101) (lf 48933703852101)) (node (lf 942183) (lf 9445804897225986129928) (lf 942183) (lf 942183)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 7717953587) (lf 954849988058611742) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 139652339056726) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 140747555733526) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9597722761) (lf 13086588968) (lf 9597722761) (lf 9597722761)) (node (lf 35737953542185) (lf 123151745122344) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 14496522328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896681) (lf 140753461313646) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 139646432968748) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 9445669822222513602628) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 139648178307096) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107132035271) (lf 9371846808334429126708) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 8560027917512914272268) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 86865713938462) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 15906709713) (lf 140748495257636) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161207443) (lf 1597484) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 12214255656) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 828752495148040219) (lf 119311441764553) (lf 119311441764553)) (node (lf 15638143161) (lf 7969876235535350530084) (lf 15638143161) (lf 15638143161))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840344261) (lf 17046683692) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 7231952413996934955016) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 8560262142076933308496) (lf 3440925) (lf 3440925))) (node (node (lf 24741763391493) (lf 963856087935942684) (lf 24741763391493) (lf 24741763391493)) (node (lf 7969930299079227113608) (lf 1008906378532094006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 9445804899425009385484) (lf 15906676933) (lf 15906676933)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 7527082315773431414812) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 1144026463994478656) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781959) (lf 9445669792535699652622) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 954846689523949592) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 900806791725056030) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 882790749048438804) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463279188) (lf 135253084520516) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 99516339626117) (lf 117653516083264) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 100059182383148) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 1130531063107223622) (lf 761931) (lf 761931)) (node (lf 9445881521099734106302) (lf 8707691956389057855526) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822186296669536392) (lf 918817891967942680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1035945575395639430) (lf 139646432968750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474257) (lf 8560226073697495678984) (lf 141302345474257) (lf 141302345474257)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 9371864809538799108124) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5033746447) (lf 9371909869724328706120) (lf 5033746447) (lf 5033746447)) (node (lf 7449976939) (lf 8707610881700160389140) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 878300893987373086) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925158) (lf 7896161313535881281566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 13153894427) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 130856380121176) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 963886874261880899) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 900819985864507436) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 8559928836122088685576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3285391) (lf 7305793459875714990136) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 7527172385566955733016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166948361) (lf 1144037459110920238) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 90169349013516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3178869) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 86864505962526) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 698139315229851656) (lf 15101206733) (lf 15101206733)) (node (lf 7449927727) (lf 9445705825730765193238) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026924169) (lf 1335336) (lf 14026924169) (lf 14026924169)) (node (lf 11511025036863824265240) (lf 123151745138728) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 15838699628) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001657) (lf 6789149506826970382372) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026205551489900690) (lf 5829873772398985314328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630403) (lf 1144024264971190316) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 7305649318299359805448) (lf 6510338135) (lf 6510338135)) (node (lf 3522835) (lf 9445705851019532632132) (lf 3522835) (lf 3522835))) (node (node (lf 999903581552459918) (lf 6641539521041959993372) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147913) (lf 9371864822732938641460) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 7305658327697637818380) (lf 7852597349) (lf 7852597349)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 963857187447619614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 698139315498287116) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248886993) (lf 118758396592166) (lf 17248886993) (lf 17248886993))) (node (node (lf 29139004497941) (lf 112161125400622) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558540946620442) (lf 117653516058664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272279) (lf 1071946878649925659) (lf 15101272279) (lf 15101272279)) (node (lf 1108019664322756792) (lf 8560181053094384680996) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10330573028832560988180) (lf 83565971046424) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 1008905279020367918) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144037465621446814) (lf 8707691939896383438856) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007))) (node (node (lf 98967120789636) (lf 85766202294300) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560262142083443753096) (lf 7822338321638029361206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 118756785979406) (lf 15369543845) (lf 15369543845)) (lf 3391821))))) (node (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1144000075715149852) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 6125057700878335901710) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152083657170950) (lf 3539327) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134702591025317) (lf 7527082316872943042590) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1044920335097200652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 140748629475366) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 98960543318068) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056381) (lf 963880277192015912) (lf 2056381) (lf 2056381)) (node (lf 123709622493337) (lf 936849887965347896) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089211) (lf 8707908128071660404772) (lf 2089211) (lf 2089211))) (node (node (lf 119307280507029) (lf 10200875032) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412670170696942895236) (lf 954863182198259758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194929471084095537232) (lf 8560172030501967134728) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522847) (lf 8781713147352444665944) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 100066027552796) (lf 31338833158153) (lf 31338833158153)) (node (lf 8117504253868195217548) (lf 1008923970718318656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621353597059760200) (lf 82473304375316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 711654507528044572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 10603724830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 10067337238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 129755660517446) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 123151745138732) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1153035862407077968) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 9445624769733565399078) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253979) (lf 98966247473176) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 954875276826345518) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564942032) (lf 8781623031379431981064) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440943))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 123155772080156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879407054862) (lf 123158993305676) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9224444023324234301610) (lf 101165136543766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 963857187447529502) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 13288824902) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (node (lf 11806492703664705601592) (lf 1144014369366392876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241820749) (lf 91268592222216) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 9445777902016500924472) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 57730333745161) (lf 100067638165556) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 114358605185036) (lf 1876131) (lf 1876131)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3162487) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 918821190502809630) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843409) (lf 828747552714588168) (lf 1843409) (lf 1843409)) (node (lf 16040960233) (lf 114360215797796) (lf 16040960233) (lf 16040960233))) (node (node (lf 1712265) (lf 112161125400620) (lf 1712265) (lf 1712265)) (node (lf 101717040857240) (lf 1008905279020367912) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287332425) (lf 16509788278) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248985273) (lf 9445480653445977653284) (lf 17248985273) (lf 17248985273))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 963886874261880876) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604055) (lf 9445471630853560107016) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 8560262136579375169606) (lf 3326231) (lf 3326231))) (node (node (lf 417827) (lf 86871887822876) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 123157382692916) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 8560181039900245147660) (lf 7315693605) (lf 7315693605)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 918820090991198236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 954873077803057216) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 9445471634152094990350) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370119) (lf 878288798956634136) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002857885867424759956) (lf 98966650126366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 10403037198) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 127555697705016) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 13690830888) (lf 2056383) (lf 2056383)) (node (lf 15101272265) (lf 936856482887630916) (lf 15101272265) (lf 15101272265)) (node (lf 70927023792239) (lf 9445795905419894161444) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 101715094446217) (lf 83567179038744) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217821732469624815622) (lf 1144014369366392878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450662480) (lf 7674737322161552801800) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 963856087936139292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854109071898083468) (lf 1144037459110920256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621353597059530792) (lf 108861583835156) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 24740957888517) (lf 918841536836894748) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015777091751) (lf 8265042151815214858270) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1098963531296833558) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 118761215164496) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523358271) (lf 918833285130780716) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 1108013062084804712) (lf 1810643) (lf 1810643)) (node (lf 17249067233) (lf 9445705834526858215462) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269907) (lf 900803493190172696) (lf 1269907) (lf 1269907)) (node (lf 57730333745223) (lf 1144026463994478638) (lf 57730333745223) (lf 57730333745223)) (node (lf 942181) (lf 9445777875628221857800) (lf 942181) (lf 942181)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 86865713889310) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 123159530176596) (lf 5436448841) (lf 5436448841)) (node (lf 13429720636300764741676) (lf 127553416003606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480971) (lf 10603749406) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558569) (lf 98959536521256) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 16846028880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 135255768875116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 15033172003) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441222253865304120) (lf 117653516058668) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15101305037) (lf 114358336749576) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 9445624786226239815748) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399830) (lf 117657945423896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 1008905279020466228) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (lf 3522875))) (node (node (node (lf 10134610055) (lf 3309943) (lf 10134610055) (lf 10134610055)) (node (lf 33538930286629) (lf 10603560990) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 1958121) (lf 130852890460196) (lf 1958121) (lf 1958121))) (node (node (lf 10134659219) (lf 123158389325868) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 900819985864507432) (lf 499739) (lf 499739)) (node (lf 12691760790363645214744) (lf 17181925504) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248887001) (lf 8781478931584518651940) (lf 17248887001) (lf 17248887001))) (node (node (lf 48929945346057) (lf 6641539518842936737816) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681079912863791333380) (lf 1144031961552699436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523603999) (lf 8560036922513145774088) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 9445795924111591833670) (lf 3522841) (lf 3522841))) (node (node (lf 1466531) (lf 819740897712603164) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 918834384642506806) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 8707800028486463782924) (lf 15638241477) (lf 15638241477)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1144000075715166236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 954875276826345536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 8707691943194918322190) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490135177) (lf 107212584779800) (lf 13490135177) (lf 13490135177)) (node (lf 31339772796967) (lf 7527091324072197799966) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 1044920335231418382) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 112163272884288) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575925) (lf 14362001448) (lf 4362575925) (lf 4362575925)) (node (lf 8265118743802991411352) (lf 1107993270875504708) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 115457101795695841518534718) (lf 7231952430489609371686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 828746454143238280) (lf 1143997876691894296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 963880284776317062) (lf 117653516058670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345490641) (lf 8781541966586139164680) (lf 141302345490641) (lf 141302345490641)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 128654337392778) (lf 9371846795140289593372) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436399631) (lf 116561655005256) (lf 5436399631) (lf 5436399631)) (node (lf 15638257865) (lf 6789140490831622602772) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537246859) (lf 10469531676) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418967) (lf 8265060166213724373022) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 11141341222) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390070) (lf 135253889826896) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47830836371475) (lf 13690830915) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 12080021548) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 6051171642093026263048) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 9003074048749571244070) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606868) (lf 1008889885857677336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874309) (lf 14362001454) (lf 57729796874309) (lf 57729796874309)) (node (lf 843843) (lf 9445831918823750402056) (lf 843843) (lf 843843)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 963857187447570462) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060552) (lf 139653010145376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1957999) (lf 9445471638550141501462) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 98966985670696) (lf 1171597) (lf 1171597)) (node (lf 35737953542169) (lf 360488) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 15570526312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896665) (lf 135256305746036) (lf 16577896665) (lf 16577896665))) (node (node (lf 118209782210711) (lf 17046986878) (lf 118209782210711) (lf 118209782210711)) (node (lf 614467) (lf 963880277192015916) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 140746616209416) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 8560262135479863541828) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 711654505716105244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912455614601) (lf 7822338320538517733428) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 900806791724908574) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 1941737) (lf 101166210285606) (lf 1941737) (lf 1941737))) (node (node (lf 7748434236364146507923) (lf 100060054863918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007679) (lf 109955995140136) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 828752501791981604) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760913527000) (lf 8560172045895129923620) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48932092846101) (lf 7895918115857467949080) (lf 48932092846101) (lf 48932092846101)) (node (lf 112713432342661) (lf 900818886352863278) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 7305739390291907379208) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 8707836094666878156880) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 10469310492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560226109437932765320) (lf 12214337590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901)) (lf 3424585)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 7822230220953321111580) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 963886874261880896) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 9445705821332718682126) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 963877532842246168) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 918821190502973470) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 972862741596012564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675403390463279156) (lf 140750642741316) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 117108525670533) (lf 1335360) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 4295344172) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 1107994368239648838) (lf 1007709) (lf 1007709)) (node (lf 9445881521099733975230) (lf 9445561719338782097446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850667656) (lf 954846689523777560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1646665) (lf 954873077803057198) (lf 1646665) (lf 1646665)) (node (lf 141302345441489) (lf 8707800026287440527368) (lf 141302345441489) (lf 141302345441489)) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 116558702215196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449698319) (lf 123158724870216) (lf 7449698319) (lf 7449698319)) (node (lf 15906726091) (lf 7231952420594004721684) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 86865915412510) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 13154607172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 135254426697816) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 963886881576763476) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325175) (lf 954863182198259756) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 8707502788712033533960) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8560172056890246201400) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 109961363914776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 17046683694) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 810734797835304990) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 698140414741495816) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 91270471270436) (lf 8523735087) (lf 8523735087))) (node (node (lf 1712271) (lf 548904) (lf 1712271) (lf 1712271)) (node (lf 101717107974297) (lf 376872) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 15973179502) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798361) (lf 7305658340891777351716) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026202252887867526) (lf 702645107840745496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 954875276826345516) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 7969732104954111623176) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 9445777908613570691140) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140077751713934) (lf 711654507326717980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013061) (lf 7896161325630509187124) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 7674593209172499939340) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716973740181) (lf 10603577374) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 10403020812) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105577) (lf 127554489745446) (lf 2105577) (lf 2105577))) (node (node (lf 46731190542357) (lf 123156241842222) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 123151745286184) (lf 1564861) (lf 1564861)) (node (lf 123709622509721) (lf 1107975676205760539) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153056760108089528) (lf 8707755005684329529380) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10330573028832560988168) (lf 810731499300388888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 12080021550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 9445561702846107680776) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9445777915210640457808) (lf 3408159) (lf 3408159))) (node (node (lf 125356406513826) (lf 918820090991181852) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663051) (lf 112162400469046) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 127552879132686) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 819740897712652316) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 6789140487533087719438) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083657170948) (lf 3211649) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702591025301) (lf 7822230222052832739358) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1098963530625744908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 107764488110136) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 13422362664) (lf 1564851) (lf 1564851)) (node (lf 14564368585) (lf 1044936279022436408) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 8781695104366632828964) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 1143997876691861528) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172895966150788) (lf 963870381587218478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 8707745983091911983112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 9445804941206451241048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 900805692213428252) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707800064226900869260) (lf 14362001472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621353597059760168) (lf 90169885884436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1155085) (lf 878288799225069596) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 1144001175226941470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 882790749182656534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662517) (lf 134153707094086) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957885309060) (lf 963880277192015939) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592311) (lf 376876) (lf 4362592311) (lf 4362592311)) (node (lf 679963) (lf 1044953871208480856) (lf 679963) (lf 679963)) (node (lf 211114890608736) (lf 8707800042780114944038) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 221203) (lf 819738699360550936) (lf 221203) (lf 221203)) (node (lf 48933703852103) (lf 963882476215304238) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564909264) (lf 9445705818034183798792) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 139648446742556) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407022094) (lf 139651667968076) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1941613) (lf 108861718052886) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 1008895937332641822) (lf 2080497675) (lf 2080497675)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 13288562758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 135255500439656) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (node (lf 11806492703664705601592) (lf 109955995140140) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 9371864807339775852568) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135164195684672269221896) (lf 9371765743541136310324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 118756651761676) (lf 1925351) (lf 1925351)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 3211639) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 954849988058644510) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 882790748243132424) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 118758262374436) (lf 16040960209) (lf 16040960209))) (node (node (lf 114358739894408) (lf 112163272884268) (lf 114358739894408) (lf 114358739894408)) (node (lf 516157) (lf 12080021544) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 16846340214) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580633) (lf 7305739405685070168100) (lf 16443580633) (lf 16443580633))) (node (node (lf 31337759301653) (lf 9371648634557661675544) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 14227767340) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 6789149491433807593480) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 8707836089169320017990) (lf 3408153) (lf 3408153))) (node (node (lf 1351843) (lf 9371657643955939688476) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 9445624755439914237964) (lf 7852564549) (lf 7852564549)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 100066766635142) (lf 954848888547033116) (lf 100066766635142) (lf 100066766635142)) (node (lf 59929625501773) (lf 963880277192015936) (lf 59929625501773) (lf 59929625501773)) (node (lf 6912794663) (lf 8707610878401625505806) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 83565971005464) (lf 10268778629) (lf 10268778629)) (node (lf 9002839869819446395028) (lf 9371756724247253647390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 828747553117241358) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 135252279214136) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 109955995164736) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 963886874261880872) (lf 1466523) (lf 1466523)) (node (lf 123709622395033) (lf 972885282054144068) (lf 123709622395033) (lf 123709622395033)) (node (lf 115457138711704186634747998) (lf 9445804912619148918820) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119307280490633) (lf 918817891967926296) (lf 119307280490633) (lf 119307280490633)) (node (lf 127008023060679) (lf 109955995140142) (lf 127008023060679) (lf 127008023060679)) (node (lf 12987084341976316444752) (lf 7969885227341442498568) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 10469507100) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436432455) (lf 17046683712) (lf 5436432455) (lf 5436432455)) (node (lf 1621353596925313064) (lf 114359142055956) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 42334217805837) (lf 954870333855924252) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1107970730551590934) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 127557308317776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836387863) (lf 954875282128011340) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 954862082686615596) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 76974940848136) (lf 1810635) (lf 1810635)) (node (lf 2105569) (lf 8707908129171172032550) (lf 2105569) (lf 2105569))) (node (node (lf 1269899) (lf 918817891968090136) (lf 1269899) (lf 1269899)) (node (lf 48933166964745) (lf 963886874261880878) (lf 48933166964745) (lf 48933166964745)) (node (lf 827459) (lf 8781713103371979554824) (lf 827459) (lf 827459)) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 900806791724859422) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 139652204838996) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 134150485868566) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480967) (lf 13087522846) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558553) (lf 100059182366760) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 14496235547) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 140753327095916) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 123151745286188) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 127552476479496) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777399822) (lf 9371909843336049639448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 12080119860) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 1144001175226777630) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 972862740790706184) (lf 16309199059) (lf 16309199059)) (node (lf 2105583) (lf 134151425392676) (lf 2105583) (lf 2105583))) (node (node (lf 12013707411) (lf 1335340) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 963870381587218472) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438467608) (lf 747687700647411739) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248886969) (lf 9445561718239270469668) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846103) (lf 711652308303462424) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115941660810297348) (lf 15033172012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 8707610875103090622472) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 9445804931310846591046) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 85766202261532) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 954863182198341686) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 9445669791436188024844) (lf 15638241445) (lf 15638241445)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 810733699129049116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 963882476215304256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 9445624756539425865742) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 918823944382414872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930791) (lf 100066161770526) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 1098963530759962638) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 118760409858116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 116553870237760) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575917) (lf 15033172008) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 936857582399258694) (lf 778333) (lf 778333)) (node (lf 141304358953199) (lf 7674674288259443916838) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972861642219094152) (lf 83567179055128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1035937878814244998) (lf 123151745286190) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709890961617) (lf 9445624753240890982408) (lf 123709890961617) (lf 123709890961617)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 7822338307344378200092) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747471) (lf 9371900862525073948744) (lf 7449747471) (lf 7449747471)) (node (lf 1908965) (lf 7969732111551181389844) (lf 1908965) (lf 1908965))) (node (node (lf 13758472331) (lf 13087506460) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 112160789856286) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 11141079078) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 140751448047696) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 13691805772) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 1144013269854748716) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 6789041405042750504968) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 9445795906519405789222) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606860) (lf 10201071640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 1144031961552699438) (lf 44535120437257) (lf 44535120437257)) (node (lf 876611) (lf 78074720927756) (lf 876611) (lf 876611)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1008893184392364062) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 698134917183275016) (lf 14027432137) (lf 14027432137)) (node (lf 8523735147) (lf 7969885235038023893014) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026924173) (lf 109955995164712) (lf 14026924173) (lf 14026924173)) (node (lf 31339638497305) (lf 4295344168) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 16846225512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 140753863966836) (lf 17249001705) (lf 17249001705))) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 680003) (lf 1008916274136809516) (lf 680003) (lf 680003)) (node (lf 1008927826794610844) (lf 6125057697579801018376) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195149) (lf 8707836088069808390212) (lf 3195149) (lf 3195149))) (node (node (lf 999886538786652302) (lf 711654505984540700) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668906183) (lf 8265060178308352278580) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 6789149493632830849036) (lf 1876069) (lf 1876069)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 918821190502826014) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1098963530357309448) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 107763280150566) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 4496818222) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 112155286831144) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 882795697320525860) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153056760913526968) (lf 8707745998485074772004) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846089) (lf 86871619387416) (lf 48932092846089) (lf 48932092846089)) (node (lf 125908377215173) (lf 918833285130780718) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 7674674271766769500168) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 8781623070961850581072) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 85764994334748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262138234951729288) (lf 1144014369366474806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 91268994875406) (lf 16443547845) (lf 16443547845)) (lf 3457353)))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 7896017197248293535772) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 1008922871206674496) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 8707908115977032499214) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 10201096216) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 954849988058808350) (lf 65424633258023) (lf 65424633258023)) (node (lf 8117540287063797563540) (lf 1044920335634071572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675403390463148084) (lf 114362497499206) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 117110136348821) (lf 548928) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 112155286683692) (lf 4094009373) (lf 4094009373)) (node (lf 761883) (lf 1044949473161969744) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 7674728331454972461094) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878684850651272) (lf 963853888912736280) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535120453701) (lf 963880277192015918) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191888) (lf 9445669789237164769288) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 9371900838335818137628) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449665551) (lf 139651399532616) (lf 7449665551) (lf 7449665551)) (node (lf 15906726059) (lf 7305739396888977145876) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758603405) (lf 900809546275553310) (lf 13758603405) (lf 13758603405)) (node (lf 9076626847213796245654) (lf 9371900839435329765406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 13154345028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 140751984918616) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 963870381587218476) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 9445399573259522048008) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 8560181064089500958776) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873428) (lf 9371846792941266337816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333810761) (lf 819754092523339828) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (lf 3178809))) (node (node (node (lf 2617434119) (lf 3228021) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 819741997224263710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712333) (lf 10402988040) (lf 1712333) (lf 1712333)) (node (lf 17114718443) (lf 101166076067876) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155209) (lf 1597480) (lf 1155209) (lf 1155209)) (node (lf 12416639157) (lf 98960341893160) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 16375832692) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577798329) (lf 7969741127546529169444) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551489900678) (lf 702645109048705048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1728707) (lf 1008918473160097836) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 8560027915313891016712) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 7969930297422576746566) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 7526983236581629083676) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 116560312827956) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 8707610877302113878028) (lf 7047258149) (lf 7047258149)) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447589) (lf 1144001175226794014) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 9396248588) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908945) (lf 129753513033766) (lf 1908945) (lf 1908945))) (node (node (lf 46732801155093) (lf 376867) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 524328) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 828753601303609382) (lf 14564384969) (lf 14564384969)) (node (lf 1153055660596461752) (lf 9445624768634053771300) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10330573028832560971784) (lf 819738698689347608) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172896167502018) (lf 100059853537326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 70925010313305) (lf 7305793433487435923464) (lf 70925010313305) (lf 70925010313305)) (node (lf 3440927) (lf 9445795929609149972560) (lf 3440927) (lf 3440927))) (node (node (lf 125355399856260) (lf 954848888547016732) (lf 125355399856260) (lf 125355399856260)) (node (lf 630859) (lf 7896161326730020814902) (lf 630859) (lf 630859)) (node (lf 1892455) (lf 129751902421006) (lf 1892455) (lf 1892455)) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 25841275035655) (lf 85766202310684) (lf 25841275035655) (lf 25841275035655)) (node (lf 59928820162635) (lf 139650191573046) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986864231) (lf 8560027918612425900046) (lf 7986864231) (lf 7986864231))) (node (node (lf 10268778631) (lf 702645109250031640) (lf 10268778631) (lf 10268778631)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1107970729880502284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 114361557975096) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564843) (lf 954875276826345512) (lf 1564843) (lf 1564843)) (node (lf 119311307448473) (lf 1071957876786708536) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056427) (lf 9445777891021384646692) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507017) (lf 83565971079192) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 1008906378532012078) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695256) (lf 8781532959386884407304) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195173) (lf 9445831962804215513176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 918820090991345692) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132620) (lf 1144031961552699456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282128667113555558440) (lf 101165002326036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888523) (lf 107212853018652) (lf 24740957888523) (lf 24740957888523)) (node (lf 93696104730989123407757334) (lf 7527172388865490616350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 972862741730230294) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 135253218738246) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 139646432821292) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 1098997066737025112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105599) (lf 9445669805729839185958) (lf 2105599) (lf 2105599))) (node (node (lf 1286299) (lf 7527091320773662916632) (lf 1286299) (lf 1286299)) (node (lf 57729796874311) (lf 1008918473160097838) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214430691536) (lf 8707908112678497615880) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3506479))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 86864505929758) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879004368910) (lf 117661971955796) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 59930162339885) (lf 114359276273686) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3154239499) (lf 10603487262) (lf 3154239499) (lf 3154239499)) (node (lf 31339772813353) (lf 139648580960286) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 16845946950) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 140753058660456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118207768879239) (lf 1144031961552699427) (lf 118207768879239) (lf 118207768879239)) (node (lf 1441222253865320508) (lf 112155286831148) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850382935736334) (lf 116558433779736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912455614661) (lf 900818886352961588) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 963857187447603230) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 1958125) (lf 127554355527716) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 117653515894819) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 1144013269854748712) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 17181139072) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443580601) (lf 8560118002699601379364) (lf 16443580601) (lf 16443580601))) (node (node (lf 48929945346069) (lf 711652306961285144) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115943860034904130) (lf 1144030862041055276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 9445705852119044259910) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 85764860084252) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 139650057355316) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 7969930265536739541004) (lf 7852564517) (lf 7852564517)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 963856087935991836) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162573) (lf 13422362688) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 7674674275065304383502) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 83567380381720) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424645268) (lf 819741997895434270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 882790748645785614) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 140749837434936) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 109964249595968) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150015983770) (lf 14227767336) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272217) (lf 1044942876092203076) (lf 15101272217) (lf 15101272217)) (node (lf 115457138711704186634616894) (lf 9445831934216913190948) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007061) (lf 963853888912719896) (lf 119309428007061) (lf 119309428007061)) (node (lf 118210990497927) (lf 112155286831150) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 8560181037701221892104) (lf 123710025179345) (lf 123710025179345)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 1144000075715313692) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7449747531) (lf 112163608428616) (lf 7449747531) (lf 7449747531)) (node (lf 1908967) (lf 118757188632596) (lf 1908967) (lf 1908967))) (node (node (lf 9887797112474035109892) (lf 963856087935901724) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669479) (lf 9371846796239801221150) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 11007123492) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 954875276826345539) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 963869282075574316) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 6051162634893771505672) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 9445777892120896274470) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 954846689523925016) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 14227767342) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 9445795890026731372552) (lf 827427) (lf 827427)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 3557187603) (lf 918821190502776862) (lf 3557187603) (lf 3557187603)) (node (lf 6510223433) (lf 123159664394326) (lf 6510223433) (lf 6510223433)) (node (lf 15906676941) (lf 135249997512726) (lf 15906676941) (lf 15906676941))) (node (node (lf 86871016292486) (lf 1144021518340046878) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772715033) (lf 116553870049320) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061571222) (lf 14496784472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001717) (lf 135255903092846) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 565315) (lf 524332) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572064459407374) (lf 123155503644696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 119311039013063) (lf 109963242962996) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 819741997224280094) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1044920334828765192) (lf 14295916691) (lf 14295916691)) (node (lf 1958097) (lf 135250937036836) (lf 1958097) (lf 1958097))) (node (node (lf 12013723795) (lf 548908) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 1008906378532012072) (lf 516147) (lf 516147)) (node (lf 12691792317210304249880) (lf 747687706351681572) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248755897) (lf 7305793448880598712356) (lf 17248755897) (lf 17248755897))) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747322053) (lf 1144037459110920236) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 9445480638052814864392) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 9445831952908610863174) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 900805692213231644) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 963870381587300406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 8707836057283482812428) (lf 16443613413) (lf 16443613413)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 7379508363183486566428) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 13690830912) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 7969930266636251168782) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 918817891968114712) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 9371765731446508404766) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 698140415546802196) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 116561319460928) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575901) (lf 17046683688) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 1130517868967493702) (lf 761939) (lf 761939)) (node (lf 9445881521099734106334) (lf 8560118003799113007142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667668) (lf 900803493190025240) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8486466154191170060422) (lf 524334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345474265) (lf 7969930263337716285448) (lf 141302345474265) (lf 141302345474265)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449698375) (lf 117661166649416) (lf 7449698375) (lf 7449698375)) (node (lf 1908937) (lf 6789149498030877360148) (lf 1908937) (lf 1908937))) (node (node (lf 112710479093899) (lf 86865915265054) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 9371864810638310735902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 12349300792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783987) (lf 127557845188696) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 963886874261880867) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341855) (lf 100059853537324) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 7969633025762309292040) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 9445804913718660546598) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 1143997876692058136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 15033172014) (lf 57730333745221) (lf 57730333745221)) (node (lf 942147) (lf 9445372553860781031436) (lf 942147) (lf 942147)) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 10603528222) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 698136016694919176) (lf 14027432137) (lf 14027432137)) (node (lf 7449960495) (lf 9445669796933746163734) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171593) (lf 112163272884264) (lf 1171593) (lf 1171593)) (node (lf 35737953443865) (lf 117653515911208) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 15838961772) (lf 1777753) (lf 1777753)) (node (lf 17249001689) (lf 140753998184566) (lf 17249001689) (lf 17249001689))) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1614019) (lf 13422362668) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911)) (node (lf 3490067) (lf 8781623064364780814404) (lf 3490067) (lf 3490067))) (node (node (lf 999903581552459926) (lf 711654506118758428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502125705) (lf 112162266251316) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 7231871351402665394188) (lf 7315726437) (lf 7315726437)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 954849988058660894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 1107970729612066824) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941713) (lf 114360350015526) (lf 1941713) (lf 1941713))) (node (node (lf 46731190509587) (lf 109962102112302) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007667) (lf 116553870213160) (lf 1007667) (lf 1007667)) (node (lf 123709622509769) (lf 1044925283906158628) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153056760913395896) (lf 7969885242734605287460) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10330573011789929414664) (lf 9371657641756916432920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 963869282075574318) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 8560117987306438590472) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 9445705857616602398800) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436549) (lf 810733698323677212) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 109963377180726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 98966515908636) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 14227767360) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 9445795893325266255886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 963857187447767070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 1098963531162615828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724904574675183108148) (lf 118760544075846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 1597504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058205) (lf 116553870065708) (lf 12685058205) (lf 12685058205)) (node (lf 1007711) (lf 1130531063778312272) (lf 1007711) (lf 1007711)) (node (lf 9408965512754617893054) (lf 8707745999584586399782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 10200924184) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 1008916274136809518) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 8560262102494514708488) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 117658213859356) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879407054918) (lf 116561923440716) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943819) (lf 8560117993903508357140) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 918821190502998046) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 117658348077086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 16845930564) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 129757942218856) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 139650796011678) (lf 1008906378532012076) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321741) (lf 9445408580458776805384) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 9445669815625443835960) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873420) (lf 7822338305145354944536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933703852041) (lf 7527091336166825705524) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (lf 3211577))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 86865713922078) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 738675560167014408) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 107763145932836) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026907785) (lf 10939121708) (lf 14026907785) (lf 14026907785)) (node (lf 12416639129) (lf 918833285130780712) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348809) (lf 16509747227) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577667257) (lf 8560036937906308562980) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026205551422750854) (lf 7526974227183351070744) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 13690830892) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 8707601867903835865096) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 8560226107782356140102) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 7822131141761518780444) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 7969876222341210996748) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 3473791) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 810734798640676894) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 747674506507804684) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105553) (lf 130853024677926) (lf 2105553) (lf 2105553))) (node (node (lf 46732801187861) (lf 548910) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 139646432968744) (lf 1548459) (lf 1548459)) (node (lf 14564384921) (lf 882796790993436699) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 8560262117887677497380) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 83567179005976) (lf 84122774184073) (lf 84122774184073)) (node (lf 7822338331541218279556) (lf 900819985864507438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 70925010313297) (lf 7674728314962298044424) (lf 70925010313297) (lf 70925010313297)) (node (lf 3473695) (lf 9445804936808404729936) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682161262724) (lf 963856087935975452) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 135249460641806) (lf 7449944167) (lf 7449944167)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p28414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181c31c86b510ca21b443987cd108a1d8c2dc8003026d21464398850a18b1794240869ea1870634860c03b012942662f59098a17f1cac2b785a2a133124484c47c190f21f0417c50bd81ce059c23e8037020142ee0b8847f09d542b62568351043a183485690b9852e426a85bc3590c220f641ca50b583ce3f1a859c6c5057912960bf80948943128429584a4a1631cf434f50af8d8a13421c1c357070542b6848838aa15715440dd475f90e21d7a854c5af0b52429e14b820a883f0d5c022841e90c71fbc43186b484f709fc13d830ea14b18e432550a381ce04da83cc61106b20f5483c5091a1221fba20fc41f0701428604f82328d6f1adc2e9486b90e621142dc4863906621aa39ec73d0fc90216438886281071f7c03e4001810600040424213855e084a84fc34f005a0db27fbc1811fed42661ab9098a0871dbc3bd47dfa0861f7a84ec02d207942660249098a137077c306820aa013184c804509987c20e0a84bc33d20e315dc0eb502d852e09c48169070a12b001c00b85f5091e0e0a849c285024542464198794a11f1fbc845d08b0c4542362988420a11720cc426503d869e179423d836c89a70d641e6903c89a3134429784d2a11301240c94fd980ea3f62843c46b099d421634585f50ba5420e23e836ca1030d3c02f83a1096a41fc8408136a07f17d4247903e9f3b0d5c7ce50818ec21fb283fc60b096a0e2a83ed05b00ae41ee42680810ea320cc3a842bf830e019404a42bd857a0c1415f503183ba40c2838c1df20e141e62618396a0ef002c0038154a0eb001c0ab507383be08741049049010141c6302805d04150e461ac83908ec321543b0428f80de0e52146c28f05fa0a327e3c0751f8d41be0a18575099d41b60888551093d41ae5e6906986260c54599415d962a1c8c58b415982ba004c0ac50678d82400a832d06520ce399c1118e8aa0cf089c1148e5ca0cb35346a282251a81418e30085d90d0a188c424887110c61aca830c1e5008607e282fc3290abe409282ac45f0a16415282ec019016e3ea23cec8570f39416e3018628a0b308c412342018bf20802246c48d0a71415e0758156a0ab1cb42d24f97848e1bfc7cb484f8f9a213a0f9c1dd006208dc0f94fb79856196c5ca45a783523edc29c45a58b4e14a42d247cb91060be43ed87caa0a70a8c43e87b590de1ed20dfc1a7037d4146236869490b721cc42d504f802a174a826c35100c20e2a42fc85510bd412e0f386170ba54126421874aa08f185c0338210a08b01fc3c3c787208721cc3a6504190862122405c83310151fa63f488710e95319e1e083a718cd20464378810a07f0d5c1f1903d807e0e0a81dc0050f0a21c43975039864e0d0a1b5c34f06d540de43887e8a06b07740f9468d8e0a1a32819c34f0bb60ecc1b5468d8d1a14e2818c26d0bba00d40fa502f8bb60edc314502d85b21e463c888710f7940ae075811ea0530ff429f8414a04f15dc19e871c9f3f0ce47cf5025a032161a811c54f06de108a810c7030ae61b2c38d501f83460cbc09581caa03b068c19980c90399406e2c49019868e405e41e883f0fad075e0d481d6a02b12ec092c7430ef90486090800b0249404e0f2803d0bee0a0c0ff501180920dfa39ac74d0e67001439a87328c7f18fc201439980e60e62807c7030d6e1c6c2978694a01b1624388900b90ee20d23b3c86f0ecd0e661ac84c90c320e62804c1e7055a084a3a7cfe50e9d401e2ee81f2a00b0b7c37d500386761c62245c48b092a14e2800c1e70c2608427ffc54f084d3ff635586f89ff7094c15c4ff98092048a412cfef0f7d1ce639c882509d53fde075815a8e3f1c0c38f4ff588d614e27f9c3cb1fd121867f986288e7b1cf44304ff39fde212a7f8c5f900960e027f7c8730f0d3fb625384ea9fd70f447f4c6111fc11e3e023828702451d063a0878e9fcf008c051c1ad01453f9642a882487270d641c94fe186b20e527ecc3591fc11de67ec87789fc711047cdc7450efd200e7cd8802842b1c0c10a86170c361c7a7f0c61d07293f7e30d82129fbb079c10a4fdb81d605523ffc7ff1fb321e441a4fd78236042c0114115820e045401141bd8aa206f27eac54f09393f4e1ac83989fa30d6430e83989f9f21e43ff4fcd8fc61d7642a875c90a7219c4294fcb8a96108a7e4c8730fbd3f1e30e8212902b21e440a4fc58ede20da3a2c74510051e6e43a879a903b20fc40e47438e8620627e1c81d107e1ee27e0c7e510661e32410c7df10e6208238cc7030e313efe3148fbd8fbe21cc4254fbb83d207ac1874fa3864a3e8a7dcc7d10edf21d43b74fb781e2075a7dac7d10f5b21d43d64fb386b60d7429c4fb188ce12ea7d7c3590c2a01cc1ca4fad862e28c27d5c31f021e0d227d4c1bf03760c7c0914fa7864e0c945bf4fa5848e0bd41514fa3849a0a8a7d0c11703393e7e0d4814103ad3e762fa8382908721c43c847d991060d0c3a4c7490fb11ea63a487a88e631cc442185b89f2f3e5c3884f9b90ae21fa7ccc2471f2f21fc3d2c8570f491e7e43c879e9f2b03ac01141d9835207627c9c46b093d3e463e78f8f90f21de27c6c8810f0320fc3c0487790f221da3bac87710f21f3a3a3c7470ee90d2e2ad8588837b069c08881bc8693069c0de42e586960b941a44f8b8342150418b81b28b1b068c2af83290395162e2c685150b15) (q (ReplayFast.packedGroup 6 0x21562f583dd10a93e760248f9c90ab011442a51678ff6209a8b2c5ed22c70a040ff516180ea3fca8aec26f22b9457e2f4836aa2a718448a9515d8bce07d27dec5e91f79456e1ff8642a2b3094c15d4825904a0b62898d1310201455e304820895d70af414b8aeaa2ab01d410850498c120154120807f209208228a9c3d1051d45460389000a29f08442dd81fca29b09f40fc514b806e09b40fa514980ba0a5c8535147902220a289ad1351095451629484cea28704f4079418580ca061404a51418bda07f289fc0390bd244ec136913d8fce1d040fa513b88fa0db27e0c5e9206a3f041b651398bf207f23f6c1670e733f4425687390fd944de01e81f890c340442ee886090eb00dc1a780e710ea42f289acfef03e944ce7f7884b0c4944c63ae878aa25f0b0c0cb512d821e44ae18f91298aa60d22893c5dd0c51436601c836d03ea11d486c51258c0a0884104442b80aa08848674425884a14b42155111806e4442891cef32109448619c82baa20f176c8834fd180be3f42415c685207a1ad441587e2a23f1e743ac511d8b0e446e3e28836a23303ac7fc51178c36084288ac25b0e09126624c8384a2271aac24d5033881240ca888c47d06d1443e12f82e2a21b176c311507fa0fe37ca885c76f1f15442617f81bea20b175c311507fa0fe44146f951078fca4212850c05d214144160348e63086a3f4c30a8e6aa20718547e95101867a43fe2bb81d88b5321342d4502f9f92212c81750fd8bb218a2842c033210943ee2f2836ca1f304bc0968a90a1ef04bc1c550f585f60b02879c5310b4543c612a80f2973b2dfc09a8b9ca1df154c0dd50ed8a9e3f9e24e87e18a6a108a316c8090fc118ae0ea852f1fcd16a631685a90c5543ae2b881d4a0ff41fc7314f9d89323e72873c06907253f9e0e981d5060a0c1c29880f31fcd076e2bb81daa18f100405150b9889e29527dec40b06d53be62198df29de73ef48554eef9de63be41d98eeea15b10cc772480b90162132855c5db0c4d42a630a8396a137399c1de8e64a10b102c819507f88663982779c3a7073a3bca83ec5f1070141ce0598022a05315c40ec50078a9a0c7c0df4fa98e52169277bc54d037521ce4398ef7074e3bfa7d1c61704213bc67d18ef7073a3bc27d1c3b1074a3bba43cc5d70c4921d63ae800490e70ef41d28ef890e318741cb486f80aa41ca434c3af20f9219e0d38fa890af0184856421583ce085242ac35721cd211e1d590c6907f0174854483d86ae4212419c35120fd20c603090b8905f0774803482d889a40a20d9c1a10365071e0d181c6839b068c0e641f583ba07d20dac1a1036906de0d081b6836306840d84367869e0d9a1b4c34f06d11f6e1628fa2839f068c0e741cb8346072a0e4c1a303910e2e1a8838a8413077c10447138dfe1c4a387c6ff0e1d1c3637f870c8e231bfc38840e98fb603a23ddc7db0f751e0e3ed87828eef1f6c3bb476b8fb61daa3e3c83f0f8d1cde41f8736900b20fc41e47fd907e20123e6c83f0ff91da641f87688e7f1f3439f47538f9a1d4a39dc8330e751fbe41987ee8ff7215c3fd47f590ae1fd23cbc8570f2d1fce43787f28f5f21bc3d747c590ea1f123abc8750ead1fe643a87f88f9321e43e447b190f21ec2415c85510d1202643388088eab21cc3aa472f90e21cba2dcc8470b71149e4188526905320ac2934827905a149a3e4c8270a4d1f1e41785268f8b20a429342f98f920be23e1c7c505f11d663e382f88eaf1f0c17c40e98eb203a239bc75701d1001639b80048e5f1cbc002473b8e76001239fc73f000941460d390aaa08f018484d428f86b20a3a100c1e5040140c60f390468e0b1c1482841f38bc607ca31fc35b0c7d40762b4901ca0230894818469586ae4042079c1ab01e508ce382869483d307a411947178e061c5a38dc7030e351c76381871c841f079c107440386b6100a0dcc1a7037106ee0d381ba8383069c0e041ff83ca07fa0fdc1e503f507f60f281fc841b079c106437f86ae0dfa1c2c3570709190e3838642872f0d641cb425d83d609720fcc1e503f107560d481d483b706a40ed41d38352074a1c0c35707010df61ab837c908b1864422500980e240227efc1e91fbd43a60369000a0430cec81050278e06409a7f8c3571fe1439e20e8380a1cb04e4011420b8c0a077c820820aa12703ac84950df8bb61f9486f50e380ce0842410c3cd1fc113be81e882109dd43860348fd2a1b7149c17c90db105d420e1db9082a1bf00dc84150dd8c2a3f8220fc5f1083d436e41f87c8a1b3097c09150a1843e428286bc18d00764352154c2a9061d422e01f83e3057d1f9684587e4a01b1574806502d843e40b286ac067012941068208628a1030a6484042af83ce0abc30d820e8423079c108505d8aa64172109c1e70425434e24190d1906e203e43a880ea1070d3c2ed9082a183015431490c1219d43367dc83409fa30d44866449780ea3f42246c49709190db61a7836ca14f077c10550a183be18148534fdf8c7a428215ac07103ce0ad47ef4fc783ce3f1a867c02902e20202866c4ad07152066293881910de20aa7e3c2ad1f8d432e04e8538a19301bc7e950c78bb2416a109c61b0425213e3a9884f0c4d43064278752a0f31f7c040418b83164302436c07320f121161ac807309920e5a3b1c611072b0d6403483948007) (ReplayFast.packedGroup 6 0x3f3485e4131833e069c0d4813103c2078c47388af1186251c18e81c50dfe4812098c13119421d3c643413180a212840d4873d193a327c64c8c7924fa180484e847b10560d3c04c87e7157204c439f473d8e9e320c6428c8124fa4274342873c8e9f05ac028809910ea343c688927d21761d3c03e472f8a6614dc267802518ca31b462c8c5518b6315c63b834f217a11f4073809900b212bc3ad89370e5d13060d585330a6e06a403882b5055a3f1c265815e861b32dc18684c119ee33ca260cc6318be31ba186ccb7240e19dc63080071f4606b46344301996e0c0418684c1195e17cc903804703f60a2c3728c61035a3232630ccfd18de318410f8c62991b19dc6579207000e130465b8fa30ce631a66348d01191a340c1148d1c9a03341c1148d28991b10d46498229191932be2608cb7195e318c62f867318dd32be2608caf0ce633ca657ccb70ce633da260ccaf240e010c2604caf8de23172639c0cf01c9317665b8c5c98d331a462b843518e531766578c5c8e7b1cf48624cfd9a0233f2657ccaf044e334a679cd05044e33ca67bc22919ed33f6682822119f93406114821d1a01317e112822918bd33de637822319ed32de339916b196e334c1128caf250300f4903516b81ba1302898c5f722d5448e2f3827322611e1e3c39010a08b411481a4cdd8a0a0fda66dc21900fd322e30483b30436448a63dc56b039918b600380ce8bab18b41b541ad835a06a42ea44c1835a06a464584c10bab01b406744c18cee322c339866701ae317463d8cdb19a632cc66483c100aa088426092790baa1764657828319b949fe7c88344991719dc645527d87760f0c6864c8b9992199c645843519b549ee3e88340a4f30f042ee8227098149de3ce87d4a4eb20d42c252738d7e132a42bc3ad10ad0da60b584ad232103de7e4873301ee0da2938d0fb213a326a937c2dd051549b6253838aa4d70f6c20d848f06f917362e68650897f015c25f438b80ae0e2a934c5f124d146268c4807ea4d3106c1c052678766448a932c21d02ea0202931c5c50ca146368c681f299eb0f3c86e4c6598ca012c01f8c5e98cb319401e8cf4a4c3157c91950a3894e0a4402981632145497e1948344a4bb18748aa4283850607ea92dc0ad03694966326864f0ba5495e3da87d2a4ab1544050809b0a720c0c0df52538a8246ba1b9c45506e60fe2928c14d02a2008a927c55d0dfe06842a087c4a49b11ac278849ca4970d5c1ad8420a4930ce42ba815303ad491e2ac855d184d49161fc83f10c223f4a921c3390282074a920c5750286075291fc4410e8a206a91ec5750286075a91dc3350cb63e5a91cc339029e074a91bc0bf038148d629a8531099d48ce0e692318ef2161a917c4f5243148b62ae855f15493d7e7a78d9907463d7a915c3b5076636aa914cf511b120f047ad52278a62109c211804923b1489627c91d6a44715b427c859ea443119c26e8486847b0c5411e521f9abe3c0c1108ee0a43b1afc2b9871aa43704448285209863e482211ec23104794866088849ca42f030c072521590fa1c3a909c0c90cb6091a908c0bd03753e6632d8f990e25483e30d820ea41b11cc079520b866e15ac3885209821e06e2903c5f303f91ea612387a9088548163e087990475480e8fc8246a40301c410651ff8be607ea8fec6c10e3547ee37f8c3ca3f31e043d351f7840a090a8fac4590a9642fa8f9c79f048d47c628785a4a3df15348f6c7290ade47ae23185a2a3d30cac38751e78a02475a8f2c88123c720142268582a3c3467c25d51df870e132a8eec50f23ad476e2988426a3b317c41c151d78e5a46fa209c3fd0825475608b849ea3a71cac8df51d18f6a1df28e7c5f50701473630b820ea39721dc38851c988de03ca409c777102546ee2b491baa38f043c14551c588d613328e1c2050541470607a8348a37f118c2d251bd87fa110a8ddc0c9039d46e67cd8442a36f15c47cf4759849a08143ac87a504891f2e37f86b1049a1f2a8dac619072146b62b383fd235946ce32d8710a36315a409a83891fc6073a8d7c0f9036546b63888803088516862b785a0a35704741a447cd8f9a22023e3c7c711011f2e3e58712a353159c1c486b109b6119c25b51a78d621c3a8d2c24d0f81468e18c8543015a03fc0db45a18a0215242d051a18c26083a3d4c7a9100d467e40e8880a33b17dc0fd519b880614e23b2c76f0ec9466602381f8a32f1d1422045ed8bda07ea8cac1fb03f216ec0038210a32701cc1c9519180aa0eb430680810fd20e2a8c7c5ed007a07f2412d15d04de20928a5c16f229646363c380009f2b01ac7ca518b8c1a0822076c0ed04b946263a8884d21f91e3e249878ea24b1774015874d0e963fbc421882f03ea449418c82310c0a015489290a7049a0cb43ab87a1048d433e03790dca0f341e481e50838052433c3ef9082a1f7120487d518780da3e8a8c2c6050c51460e12f81f4a30300a41dc913aa2ff010c0fe51698bf245a28bec75100fd45960239164a1b317a486c517b808e17dc14381fea2f3205c25b5177808a0dfa8bac5f900960e128b9c09d0c7d12fe30183af0056177425f46418c8207a28b8c02d010116a63a885a8a2df009c028807ea2db130c1e48870a2d70a0c0ff516980960e0a260c0270bfe12fe427807e882f105c20c84c1097e14e2898d13103e9))) (q (q (ReplayFast.packedGroup 6 0x17de14485f705154ac619c82b8a55f01cc0ad52ad87fa1ea2946c56509ba4a32955c11d1f253e662b38f98a553220438952a7846208e27c9c4f31f254a962b08fcf102a110c29184baa547144431b86fca543194c8b5529f8812328294ec32d066a30123a3c74711011cd639a8080a27344e411c4d6ba0ca2c5230dc61b057535961998335158935566b28d55044a35aa94dc65f0e31456e32e915aa53306740c984ff02bd4a5e7dc834498c7159463147658eca05f2949c54525254a562a28317252703ec0d95291843639ca947c00f0042047a352c4710d721a9412b528d88ce318a945c4ff09a14a261d08d8aa4b7075c03581d89a73496c6b74d359a6634d41128d388c37186c0368210a3ab159419b8c87026a4752943d2870446087472d52879a86085c6a0528589fe4992941cf1b1ade088c771527d844a396a938c2530d820ae2937c06502b5483e8e6920f0e3149ae3608c589f6313747d842a18f3e1ec4122870b0541054e3628153057549a609381d69a3b154468e5265a41e42d4106807109a1496e6b1821b1b55495619282cd0689493609786b1054948fe12182f5053d08562bb833d042948de8c382b8a3e747cc6014fa58aee409c62c81d703b2194c357812701863e92365c6cb0e3d48be09381caa43313fc0a18196a2b719348ad52038d56045c146451f8c6e0fda177d0270cba0bba0e3c1c70a3e07328f9cb15040a2eda8edc6530d5e34928d9c567236547567c681caa38f07ac84151b18a52476a8d7c53b1f55071e0d18f8f0f3e071c3e051ab8f9e0d1a872c13f21c9469e118823aa3170e2474e4d278462349a87fc33d018643fa8b6c6a9051945ae3939066a2bf04e48e4514b89ea11ac836513d8666073272bcf271cae0a5c79f513b823248da11ec23d22731e743b9512186de493287dc071042143862bb8f9ea0bb042408c8022a0970cec12986370e4e424483386c120ba1bec810865d0cbe316415c82bb0a2207b4825802102ad43667dc8346a18b3e441a34215842a01b487f50bd8f9e42ee7c7901ca163041401145a783ae169c0ad425784ae08ca84ec02902de08a443447698ed21f5a848c2570d4a403a841c2550045417635486f4a09f407419992029a4f47cc3b641c784860a6c0e346c9822e349a363c6c90d8d40d66958007007e3f4c1fb4dfb9d5a398c10d8e769beb37d46f9821b1bf540b60219140970f0c9c5c350159f720b925c3c325170d40361ab835907dd3fb609a81c69f9b214c3c44fc1a4fe407a7dec01902b51a4634885d28ed71dac40f4d2b87f243841f74d2980ce0832210c36f0841349e1b78507094134962bb833d0e3d347608e81c08d8f1b1c2e94c8f8aa2323a683c5051a0d344e28392189a233e3c3e7834099330c7c64c4d0f826a15940e54d0d822e1282683c36f0941341616b82e49a071e7c3e74d0184a6448267ec31f069133de19791b099e71bfc80642a787420a9a397c60d0e5d335e0d3925499a701549324ccf876e420a65bc00920b932363558c8c98ef154463b4c5b8ab2316a29bc5e70a6d32ce235922e995f0c7c8e34cad863646ba215c3c3085512fe11384be995700c47de4ca980723f02653c037227503a60d280e88e6f069439b4ca582ca40b264ac31d192932262b58c88990f0cc46434ca18072457a64fc061231532761dc909c993700dc87d4c998aa246aa419c07322d9017e02f8832893317d424c4c97809644e2438c07510e108060258200992b151c92d4c938a8e433492d4c918a8e0d147dc925a991f0d240df809b1fad3236129811d24dd322619b870e990f158c8d34c858ade0cec38d4c83862a0d02640c56b1f1e21dc0e582990e1d31e6391855d0b0d31de08e86ab093d31d605e921a98df04ac2c64c6d8d820aea634c5590a82161a632c727204d318e80a81ca98c30c7c0de4c5f8aca04b40e54c5d8b0e402c3874c5b89b23ec262cc577067a1c6a62bc3fd0a86149a62ac6ab23a9251e0a08339056d24de35f86f691cf012424691d89187154c0df48af8ad21c6c38b83230ca646e40e646b78d7a1ada177c33d0aee409c38d865f0d6d076e19e81da854f00b42ed88690c06176c82d802d109621247e4903706da13741c542a5854e0bbc15241c98ad23f8c0e448758ac2119c91f84b8905700ac2ee88688eb73f247f790d88933012424c474f87ca1d8a39fc0390bd20db239ec06501d605fc0ad472f9fa242448a4453784e607d2299c5f124d51306820820887bb0a5c105430d80d6033a180ccbb199e0e7c66142838bd200e487d82732279084e01c85e9206907b600b904e83c70f7493441e18bd2452a0e2c5db230906b62ed836a833f0f1c93441318086481a012ccd70ce60092041c047240d009666b8301196e06ac0d4830d18ba07b42f99207008e0a0c003802503f6097c041813118ca31bc6368c5918ea176c1db913b08fa1f8c3ae8fe510be42f48628c5b0d0a31dc158815502be05847f6413199a60884659408399ae31742f981fb04be0c341418301240e012c02384a1004a001c02181ed196e14cc1848537098206b41098fa30e3e133c39781310106324c6488c89192a323c93e819f213904c66548ca5192e329c6568cab0bb6460423e86852161020e02881311a4a343464d8d2724fa058c0419270826304c42578d2b1a2632842ed9181033f) (ReplayFast.packedGroup 6 0x7b266dc02b19b54e5e36a86dd1d1d4136306904ca72b3d441cf8f60a7271a7c2d891489ce7397473982191a894e4619e81d6a71f43647c5538d89b231a29c5cf67108a42d472c82971e554d369a691e8856f21c415b4d67842e359a2cec52f0b394e269c48d5f1af2085c6b65389a712088c10e8ee0a7133ba410c8f188937153c24d4f3f9cc63e041378f3e89df11ec27753879f8a16129c2c12b065e35a29c1ccad2086317a9c0c24d25b54dfe0f78e62a6fb14141f74d35819246e20e7c337039d1a4e69a8692a4e30b74938504b85ba412a689c5511a2520ae113882a996f069c65b536b862e4daa7f6c32f1fd9457e083915ea3670cd48d94c8d863e323229bc0350a6d494e18d9252a6f700ac73151258442449207bc34f01ed1d6619687588f970cc43e55379a6f2302c27289aaa6f313a427189aea6ef0cc45be5363862e4d8a8e5c55d2396161a57ccaf309be2be29bac32b064e0c945c55373a66e3bfc9b8cd810766367a9b7c54111694db618e81b4a15f052485747478e8e3e2a9b5c31d169d4da69b48c3709b230ca9b4c4df09c6311a49dc93b124e136449153678a2213fc1cb520385c2480a49dc4df09c624ea9b2cc95166d4d8e94b81b484ab041412a4ac18aba157c2ac8ac0a6c317d41c2535f8652317a9aec8370b114d6e5d784d917654d6660f84d918494d5e55f935589b22aea79ec045070135ce6b883a11ae53cee79d83a31e794d4e2ae901aa6a30c5c80d534f8b760e5a9a6d3211101472e8e58834a697043c0ce53498656406a9a3c51107ed4d161f9835706e2174a9a1c32b19e54d0629f8b0aa67f15045184d1d863e347299ec07b02f5324618e8c90a6770c5c0da5337a66e3d4c1d18f62a6734cdc6c083a11b194cde1d783bb1e8d4cd629e893e84ab11cc12a53339fe20df434a85f505194ca6994837ea66314f460f532f9f224ada996d32d135e138460d532d89ca13644d8532ba656271c2708c46a657139426c89ca946b150429f853d1469324e18e8c9298bb157462e5329863e046402281b88b9b16fc2e653279a963ab474e84bf1cc5450e54d8a5f192a276a05dc0bb0045095612a9142a4c716ec93153258a8214fc51b469d8d3a397273ece7d1d7e086c73452319a4a0cf442281d6a163203c2414f298a8214f451d471f85f61c7a78bc04121613bfe7ae8f71075e365a76fc5f106f93b7618b831514013b663bc81ca9ad3157c91881ca9aab35a476e8ed90436089c6aa4edd9ad208a410f8d549db3355c1108ed89ad335a476e82170446355276ecf17043235da6b4cee71dbe08746ae4d5b9dfe356c10d82271ad1356e6ad82211db93bfe77f8d9f04323ca2991c53f1569420e29f8c169f770c7c0d38fbb21060c3a990c8050b114c7e199832f16f9230e05e88c2a63b157c194931b8b121de40e65319a4fe073298bc33324c14c5619392b714d5470e19691c2a62714fc29e8c3ea62314ac07952338abe0ca4919530f8ab212da7dec0111f791a8e96790431a1d1a8635186a0a61b32547dc92b6958b0cac1948ac4a61708c41225309992e47fc983d06108494a4607f9291259d4c1612692f4a60741848cc81b899671544659530181de0c3a745ce8b15de2b8c1628afa9c23154424e4e07821a06e2159c33d24d648740ad40ef856603ba348cfb30d2214e269acd350452381a349ce051c22089c69a40ef81de1a4c12e51d1865e474297fc20d1a5201c40c952fd83de358a05fc553021a02fa3b9c7d9190d08e60d08773047206da95dc33125754bee2ba9086a5f307bc73852f78f9e4ada05fc0bf03754b9e2dd92e6a5bf1c4c35792dea5eb08c418c8756a5e703f462552f1858a3442977c00b06fd01361bd804ca5c71afc971452185920a8a123c2470f521e8429087568f5f03e418d81a125da09d428d87aea5db0c6c07c929119594bae12d82b884ef093413b52bf86564afa829c33125761ac40979052a577158c95d4fb5849a0b147da52e985a64a5c65652e78b7a1982972c4ff0d8a1bea96fc2f504964b7a96dc12f25b54b8e2799086a5c31abc3ed511f864a0cac602486f825a05e2365c3ad0c1a21ba131c33b0d9508e61368263223e08e23b9c3190ee51ebe3d787c284cb099411c52b3a5661dc24a3c231064e090c3ab82030496251a96ec72724d51e761928c828ee71db43b987c10f3a4b7296fc2b90406091296ec2f504c208e296dc3310d62414c643461ba486050430d89468e0b096c3518704a5b31b140a490b324ba4a2a703c2231c0d4b5e7ea853520454b568e19257a4ae0d02969c6a70df94b463359026a59f0c6c2a280ff03654b3619283449a1f0cbc68752cb88d641ba948c7710f5e09d28e8c1350aca0a8c8e881ca9f6b0d047da82769d173a2c5e082d117e13a2e16382cb17951a8635385d28d3b4a4474545ab8d4216ac34e52c9862a08ea963c56b066e072a640c337190131ee19b8c7aa58b1ddc40f45f78a220fe2144c5f7007a0a22961c21f1add4b06278846b1fab0dbc7ea52bf8fb21c4295ed1d1053d17de14485f703f9147e288851ea5771ac438952b988d613c42a7836f0935053e0a7814b00453fd62a78f929a87153c7fa46419a9a350c10d8d40813f027c320513b8aa60c7c89d52b7862a0d1a95ac77d25671d9c0bc41538672054a955c6ab0aa24aaa8fec33b23f9)) (q (ReplayFast.packedGroup 6 0x10dc79c4c7786b20d5c1ae86ab222631dc2508529116a03d408b8f8b113e1db42708877128a166426589570d5e330e2ae87e0997f402c2c1445f8e5a117a489c3a51255117e2d283a508be24aa44dc4df09d2226a2cbc14309990e966648597074a0d641cf83b11d390e961ac83570b2e3a4c1d28e9091d7244c1b089168b2f003c2e081fd06b23a7c2cb835711d6038c66148eb8b2e0d5c6638cc901ae0374335867323ae109465f88eb11ca114466a4cc981c6165a663c59701c6165c1ab8cc701ba19ac3398cc9046e3e0a66ac43d1c2d33266f3839d1bbd331e1ac83571de2398a661ccc31e9a0e847b84cc3874e0e747a94cbf9eea0e747ab4cbba1a2121233cd337075a0f0c1dc8f4887570e7c1d58d828ce324fc1b089348b3315cc817459786ae165c2cc83ad073e33241d5867d1b0516662cb8cc90b320d641ab83c3077219f47a4459986b20d5c2cb8cc91afa0edc33e8d8e8b2f165c2cc835706b219f499b459986b20d5c99c8d9f0cfa165e1ac83570b2e36046c6839d1b2d165e1ac83570b2e0ea41da8f468b2f0d641ab8f4d07463d722cac35906ae18dc288809307e9164e4a2889f0042005c4668157025a388a2c8c8cd203a24021a6c4311d9d0c062a5924a83db0d641ab81ed0b220d341808cc3073a16522c8c359198e0e841ce800319a90d361a681ed06b60d742c985990b22165c29c459986b243dc0018df88b270d6c1ae85930b3214e21a6c1ed06b23aa4822839f0b2a3af20f6cfb306b20d5c65f8e9b1d2232ec1d2903d1d29000e1ac80031d3a19e47544003a20e0e6c1a68017001e0e8c1cf91171d6a3af46a981ed0dca1bc476b8ed51d1e179434286690ce2025415f8ed11d9a03640b08e511c02016414c84b50005445e883839f0dd619e4755510786ae3a6c33c8e92a1ef0ec41ce8e9ea1bf0d641ab90df1d220e9c74b50df873a0ecc750504586b20d5c74d839d1d51362e07d8e2e999333241ac83571b1540361dd92889b17332c6be83a51afd332e1d8839f1b1533261dc900c8b2b16546648ccb207a3ad2469c46111a540be1ac835d24e53ece822902f06ae164c2cc8cbf19763eca822c3571d2540f62cb85911f6540ee3b88811090933ae2ad858699cf0cac1a2459b8892395a2cac59b19ce166c2c7859519d63eca817c3571d3540361ac8357077e0eb47a24d379b46363421e8d369f070d647b98f8308623d923f2d08507661f92155c601076e437a154c2ab05513ff6033818a9f0f01441e0807e9d6f014c75b4f6b908640dc87b90a680af015c01590449d6f00ac0b48223010100ce2f080329bf33dac75b8eab074e3a7a256cdf91bee160470044ab895639142578ea6895712b42558e4e9f0310cc6ff4f6f81ce40ea7b5cf6b1d5a0eac74e4f6b877a0e9475048fb8a92167a462c8c5019223ea1b6c03906d93d6616e8ffc86cf3d641b34f6180ea3e8a7accfc9109644127a8d02f20793cfe3f280329e47180c88348d38c6e0fba019c03311a539668be884c9caf18dc806473982da1ce239ec291094e1cf2720c057005205bc0404db3886e1f226d2c15d15f9345e023916298d70ff488d4c6798ce31ac1d78d169adf01d467a4d3f80a605a44224d3d8bb60eec84f497d8bae21a24bdc02700fd237e30290fc91a710441b54845877645c2312c5d90c4920fe261919286cf177c23d840906cd175620485e10baa114a3f0c72323d1192e31c82370c951efe2a787e10945130630284c08f7b190411382211cb51cbe2b58335203a196c3c092a88db703ec95992928dab0ca42af901a8da304ac80f82c925691a7e01685e106d9183e0fe85bb21f5179e10b872e894b019401d84a485b30a5c16c87bd0bce210c41f45e78f7e1ef442d8843272516c611b824111bd0a362d8869e83db183c0f6800704221b5436d939703da179c024803f0da21b7402580070c1e1e4433e88d3051a0e6c5658387108a0e5c0cc86c512f625f479f938b077e36cc1378d6295972b2c69e8f6707523dda69ec3ad077e3d82565cda51b3a0e946ca48d391a636940b98d3c91a705d40b78e408f234a0c10e82171ac5179e0f680070c1e0e6c36d86d50cfa3f844698f611e960ec47b341ed8daa1b6c0f685e70cfa1e446c48da5076236723c8c791077e0ee47a847919eb20ed47bb45e78daa1b6c368939703da179c1cd87911b4a3e1c7b39161108a3cac72c821d02d20a5c64b8f01005620923c8c39b0daa1b6c9cb81ed0bce1e441df8175272e1b7436886d50cfa3d847c0884522c2325c72b8f2726f6398c10e88248f234e5c36886d51b6636548b088451ade34fc0b6805d052e19ac6d88c970c12358c137821705b21e4485345e78bce0e941d6867d1b39179e6d283a9273907b636d86d503da179c33e88d391a63d641ce8f7691a70e1c1d293948d0702f421245e783da1b6c36a85e71e963d9c1d8867d2729179e307839b072907b631a839b07060e042a7939b01ba11740f68673273107b636a86d11ede18d4307838108ba0e0c1ab9397231e4e7c0f682171e46019c88b41ed84de179c6f280310a9e11d48ae878b10be1a7c34188d32406025400a81ed24b20ffc21348d391a62b2c92c82371ed54e7e3a78efca7371b6c36a939b0cfa3ddc33584311f094e7633e8f76a7371b541d2867d1d694e6631a860f084e46d47f483ff0d72) (ReplayFast.packedGroup 6 0x243e0018493121d24ee1898906922f0cac00748f1906a23ae43b91b29127150467546718a8231e480b8ce68b37166c2c4458f8aba0cac812435b862e15048124301a21620da010c31305a60d12007c65b2395000e0f6895106b60e6c0078ecd1b123ab43b280030041003e00788b4804319fc456400f83da2544249835b074a135c0d78541001e13cc40c8ead0eca161c37086eb106e437c3b7891f1f1603d47dc88f0801f06bc1ad839b06b200840078357023e0c04449891701f638a471588eb073a1174716430183da25442498e3703da0d6c1d2895109ae1d9437590df0b1620dc3b7893a83db0d6c1d2839b09f214046e981ed0b1e22b43388673060107b60f6872123d5374e2a5867086b70d6c6e989509baf15bc38b4dd388be142c495435b86b624aa66ac58709ae3352480c5db0fc90d6e2498e3706b620d443b88d39202255a1adc4931c6e156c6e9835b26de161c26b88d29ba740bc2c4858708923f721adc45706b51d96822876499cf0c5c6734dcf88623aca480d1b3120137266fb8eb1087a3a726a9ce811d9e09046ff4949863a4a4a490c33718bd239669c8219044e3cba46bcd531ce1234631b86fa914f372473582371d91227e6e08e61046e3a8a40cc55d0ab225222e4cd9d04323c9a2e0c3a7078235f200ec72d0b45005e2e4895108be13e4285872d1d2a0d640108017113e24ac4a2801d0ae223340ab85c0803b17244a8801d0a9a168c2e4846312a1007600e85c912a2116433383008b8304b41c48e4483e320647d8401d914e170400b800f06ae0074333866b1f4607f406088d111ba07c420784091bc2375c10d8dce83e3003c2e081fd002e3e8c33585c912a2118c22f835906ae23940f88eef124213dc1f985d581ae41fa0f8c5c906b20d5c0f8823711ae086c6eb85d51bb1235e2e4835906ae37846f185d5873a1752468c00f003a03042e081fd11ba234475f835906ae086c78f8f211bba0e7479148d186b20d5c7778f031dea3bec7918dd2914f17244a884630b82005c007801d0cce19ac7d181fd0182398c6ed8f251ef237ac10d88d7114e02b44684ddb801e17040fe8e6306ae23746ed823711ca104478e821b1e9d376e6ed821b1bd13a562e4890f92a2143c22f48eb91d6243a6cac72326853626226844f124124d6688935e91e340bc49a8957116a23c42ae93871929173e6c48e951b29172624985cf0b9219827eec4d71cad3ab62498e3792ae1c8c48f4dc7881610246e3435b86b60d5c71b4e95874236aa71dd22b2451233e2ae855f119d38de2a98e9498d7124c4a8493b9c6e3e2a489c5411fb922e69af8f9124bd22b686f835906ae3a4c74e83a11d5922ae18b86da914b150418b86d491374e1c967488b916a4b3c483476586ae38ec74d46d38a8214f44564593875e35fa2c8c46718d5124e2c887270042005c8be889b092622d226ac42d0f89124e2c8889f1136164426a8493251e164a2ccd29301f61d922c9c93f01f6164a249c59109aa226c3938021002e156c46984d70a0a166449586e90dca1b4c3558493089e31640ab891308ba22ac8b188b9114a3f74445491386b20d5c74e8e471d0e3ab47498eb31c5a039c0b2908091a70d641ab83a511a5166644d8505125622d42a084d70e4e164426a891f0ab6113c2c28835106e3f3c3b78f8b01ea3ee48b18945126a23341c483fd220e409a2c8c5990b2a244c49d85909227142448945918b32165444d87271e52251449f892b0ab20e24233844f0b0a20d47c78815096e1abc62c85909137226c908859989fe1662908c5951c223b3433847fb8ff620ea338c35906ae251449583890ce23a4244dc4d5113545f62bb82b32721135639384d491373b343938021002e226c8fe815b22c64e4446651638abe458a44dc5771136247a8b8c389087d458e8178935113e113448f8945223713843bc935e91373b3446689350aae0d641ab853f089a446c2c284d71136234e469892aa23720d47c7889f26be251288bd0170689444e2268588a21b13942c28fc52525441e329843ea1ef0ff40648cf6a15f0cf490e504f906a3e3c687503d8ef24072817c53f1269402e07e86d09fbb16147e292528ef31de42c24fb986ae0d742a784a29f670ccc9c14f83a03a0ff4064844d237122ae2a0853f11553dd6357833902824562686c6ab0a123432708c1110a1238422cbc35906ba13fc2ba85969e770c9c1a04813a59e204c2434ef189ce01ec0be44d5a43a0cf426a4d739ae63cec6bb44d586b2008400b835d0e4e40842b986bf02aa135276ac2311da303248274ecd86b60d5c2a9845d1d2b02f42114e1186ae0d747084e8f867a48f2739c553242131b6129833b18d935ce6b983af07763ce26a6c3a31a9938fe049819c9c7b3ee40d94e3b86b23aa400183a11d8d38de49f80fb113d354e6a982191d05388e33790269c2f4a1c7394e0185a20b9266ac5870b12166c49d4cc9867649c2663c093269531de1d285c906b2005c1ab892b123e31dc49f84e509b2227c4a282e1215e3f7446e890b0596331c45a810f199238ec71e8e370c1a413431b87ef1c7e21348864cc986b2139444f84d9128a42bc48588dd05960d5c23e8e84998f13644a2859912ae0cac2ae86ff06b2139444f90af12162374165853d06ae068418b92cd0f9e1f4443b876f0e223e2c23b847d0f92)))) (q (q (q (ReplayFast.packedGroup 6 0x48c2791cc9926513c5e16f92e485df1c9c1774d1d89d2162a68cc25b046515f668c8a57268215044f98afd065214f458780bd1a3a2b9463a89830afa00843e78f8f203a2b6a68cc57d0a8227cc29e8b0f11b24d0405e8c751a3a2bf44c18e7311862b9408d82fb0f3a2c5c19580210f9e21dc8d98ada8f3b41c468c91008afb2bf4569857b02ba1c8429e8b0f0a8227cc28e851b1e4615f478b82e10f393c5e64c82e28afb15ec0ae87211e462bc419283150afa14f4587854113e63d344c182cd19322b941a0824d064a147428d8f169e9b14245698f2315e23d345728f55a406325c6864f4d858a3a223cecafd15e20c94572879d05c53c8e8b5926b0ca6295c76a8ada8f3b0b0c16f8af1049a1e7478bc7d125ea2b6a77ad1170b0d3bbe85d88349ca304d47284ed986524bc46874ecd8ab6406a760c31701fe4e3a75fc2c519253ac618b938e9d5b0cac39193529b9300542e58fd31b9139fe0f381e51cfe39ac10d8ec09d470b7c96c4e9f89b235a274ac1e703ca19043768e169caf1c9c62c4e55a4d205e2722c6610d0138f64418749207138de37d866b0e2d38b62af901e9c570c5c94b92949c53157438849538e46254a713c4e51245384643d91b28843115421041eb89ca362a0abc1e7002a007c0f581572562056a6fbc1e703ca19023dec67d0c831ef43208e7b0432399a6f7c8eb207137ae35885209bcf0ca41a04de38aca04b46384149829242ca6f0c75724f536f618d92e89b7715cc9714d7d83ce07946dc8dbb042e36f2665cdf3046e37f2290c24d0a411b1e36390028cf30e041d5c67926e6332c1d58d7c9bbf49fc0e54ddb9a1a3fc49014dd9864e4c326e9d0bb0ed936ce09684e11ad134d622686d49a3f13842c34d198196000a66dc559124531a6239814d099d1c362708c68885b1bfc21684310f8a21ec3864cd58e460082243c4d908ce16148688486995f0e2425c4cab862e38f46734c8f82fa1da41a248eb91d61f3a642cf8f0b1931de2b9871698e30ca495a81ca98d70e2472a4c679a6a4072409c54501fe204a048c12d2519022e048808b0045308e36281492515307630185db0742188a04dc09b0082000a4abc1d912a30bec0df49458d8232121b6c5e908fa0db2346c68d127f122c356493b884a0804731492b8c6e1bca493c6c12009248e29e8586923f119c2ac84b8921f152c22d85a290c704ec0a280b4896b157c76c858480bf017c25a88628007000c7ca490b8006471a483c0031f7523760018f1691a7000c82e46a180061a820a7c003029d233e00190e485df000c17746c780061b1a466c003191d1ade00186b69173000c92841158006045245ac00324b122b60018fd68c57000c31545d38006174a011c003004522a61da929e9117181402a85dd044600ac44590a7115202041649135230922a62ee884e911718142ee8223208120ce02a9125098120862b986bf0e2d20660348820851b176414690fc830703ac0c184c3255e01cc82b833910661f8416e8ffa8c4b180431247e18922060c88c47df89223fe23b2c02b00a602023adc749256d1bae075817f00761d6a370c7490da70b1496646cb82ea1b2a345ccab0fbe25ea260c05519b5016e120805b098119c697a87d08b37319c68f8c71075234622cac2d3117102ee7778e62816b000c05a80ba8967000c05c90728927390c6a281631c4d0d66996835888bf002c83a43a58d164baa1aec35d074a379c2048dde874b103c2088f4c86bb3dcc6f7840b1ea90d6660e8c2309ba26ca1abc8410e9220dc3b7835713a638044ed4357992a4b3c55841eda59e2992001c1ed12a2124c0014017a3663e3480e400383da254448f89570e46005c467800306b220d41d2851106ae15042cd4357874a07b44a8845f266a000c1ab835d1a2622d222fc003074a14441ac883503da254448f89570e46005c467859a874b0e944954359874a247c4ab832b03da25443918017119e000c1ac8f8f10ee330c357845f0b1a049c94584b30a820c5c2ca8927095e40922cbcf8b19ce03d489745958b2a000a259c0030b2a0d64001891f03da25444ab887719861abc7c7845f0b1a049c945832b002e233c0e681a30e461c441d286ff124e22a425784b31c22248c29e843b8876447222fc01711990e9648f895703da25441d2883510ee1c8c46943a580060e9428484ff03da254448f89570e46005c467933519a9005e00180170b2e2544281845e8b2f247c3698597002e15ec635800306ae38dc4ab86711a1a241c16888dc8da71b4c45a45978da6165c45a46d39b66005a2cbc6d30006165c4a246d3923e15ec63589570e4615ec63584d7074a247c4ab85590a8224ac63b890711ba0b446738e570fae11249904017921e005a21bc32b01ab0c5c1a340178006005c2cb81ed12a203540a083391c6e255c49f88190da6247c66a82df106a20dc43b876f0fc21abc8ac888a81ab38dc4ab88190da6335441a8877128a321c485401780060d640f689510926165c06a8e37128a24fc26c8e9f0006124c2cb8819002e14f426c84671d7233446668437223903560f68951266a247c00184930b2e144471b892b0eca1bbc37086eb115a035449d881921be4d244ab40d580063eac9048caf0a520c1406a81d89b6738440014d898ac61bfc233853d0b0620d443b88150e1e1c3425b82f11b65) (ReplayFast.packedGroup 6 0x3aec24887df0d2a047c13f88c283bb0f0c0b58980809f004c02a8605005600d40148f9d1da617641d78981009e3acc0ee8dff00d6393c0b58f6b1d761e148c187de83bb10f43378ece80c700a40c5806303b900d601480351d1a01dc7378227043635447fe8e8080ef17e468b4035805201241148225043e35447378e811f9a17e48b4811703fd00a603b8ec5006a3a340148229044a354486f8e6e805310ac753847f0a66393c29b80351d1a01dc7628e3100523b4c84e8ca51aa23a04818860d1d9d00a623f842b1d4e00d4746802900ee3b14718903f091e35448b483af1c821e1c737447f88563a9c01a8e8d005201dc7628e3107360f8c23f8d508a6714cc29bc02900ee3b142ee85d91cde20cc769453388563a9c01a8e8d005201dc7628e31213a422c6a8442b806a3a3401480771d8a38c41e4842b1cde49748b48e81091e3b4c652883f1c9d10ae21580351d1a01dc7628e310bba40441129132885701dc0cfc19f1d890f1e92e8e80806b01dc7628035033f180c3078ea6806b00d464b8e6e806b00d47408029078e354403b8ec5044e067a1e3c03f07c6064486a419f8052067c3748ed2833f00d4740802900ee3b1471885370f0a1d7c0cf83c707360ebc7538fc7216a21c48518e4e833f38c429b8fef109601dc8938ec4806b01dc7628e3103be325c737821b033e00d46a8842b1da614dc3c68751098110ae3748028809f1fac7c040359c6200d4014803f07c640fc06b81912116025406e88d51da637fc727804f1b9614dc04c8f6e833f325c737802900ee3b140cf83c79aa200fc215419f873601dc762821b040600a402a83af07823a9c759819f000e011467a8dcb078e1e14421820901b6354a1e3c0291c6214dc0f98ed30a663b2a0cfc19f1d960f1c11b85d781c2372a1e3c19f1d9601dc762821b1c6200d4101882f0f0a1e244218853041219bc7678d530bae0f1c20285bb070110ae1cd8191012a038c0348eb3074e3a9a0eec0e31bfe012e0349080805301dc7628e311d7607746a883c300523a9c2158e8d0c1e2184737804b226249747698e810bb20884860486180ee3b140148ea70c1e3aec0ee8d51078638c42ee822710c24304740486180521fb692e8ea68c1f18142ff8e811ec23b3a215c0771d8a3aec0ee8d51045200a475383c31c62497474085a9085500a67188ebb03ba354403b8ec5078600a4746847f845216a4720402980ee3b143018e311d7607746a88171078600a44308e6f009644c476985d908fe21a43f682211c9e183c740486182e220aa0eecebb21be39bc0ee8ea700ee3b1430190e50bba38c44308e8d211e01dc7628603007e3f44727818507be035c883cf811d652186112886083bb3aec86f8e6f1c6201dc762803f21ca0f340ee8e8d044a21842fe881883bb01a406e8dcb01ae37fc04c80950bba00d40ee81851c9e039c02c91070436442e7ec8e80a20f235416f8733216a212c8c28e80a1cb01dc76283bd21c7038c75950df8bf200fc0fe434da30e0d321e3c3c7051d20ce24791688c973f6475340778c9637fc33e8eb300ee35443a7904480ef192c03b867d1d6637fc41990450c221bc4746821d22aa3a02419c0770c9637fc33e8eb300f210cc75386f110da3a340c98833130541162198ea680ef192c6ff8077208a354284acdff208b1d3c84a40778c9601dc33e8dff1d6610cc82240778c9637fc03b8e4f00e64252868d079217719a4852c43d1d9d01de7188ebb02e2192c03c8127032a01e475d90751cde4294740807704320f2c4c0867d077e3aca852cdff00ea425633e90819d4e41e62198eb2a0eb01e4816867d01c9192e3258e6f00964502325c64b21d23a02839c6e71d19192e06b8d51043241cc75383cb219e454c7678eb301a6372c3259056a0e74174838c67d1d651bae3758e8ca0bb035c6a882190752034c26084311b961d347678fef0cc607cc765436981ae354410c802b0bd6001c035806f1c9e3a9c1b48ebb07c2426484a83831c623b4c23a816301ce448a82bc6731d9541167f98ea6906705d40b78ebb213238c23f5c7eb01a6372a3f5c0c319be338c06b8d5100aa0f0493c88328e7b0ee4375c6f11d751836218843d1d6603646ff4283850644fc76986e51d75018630680610dd61e4c3f590a70e7a4132820c2291aa1405e8188ecf1d1a405c817c3d707d2373c7535017844a39bc64b83d39d76188474c83d301c60fba1e9c39b07a63acc80b8e810c0a086c10f8e6f1d1a4a048098ecb06ce3b4a80bc61d21c51aee04d8e3084b71aec12d82baa01b18d49695005800e0e4a4a8c1d503a614a44a84ff9805a0ee483c42998016001c0ad413781ce0a640b281369f9b00f486a464b881e178c0f98fcd0c953f7639189b49faf494c7e2870c9f77197c8334fb98d564a8c6ed4fb58e4e14248b582df0d82197432f86a10ded059e18b87cf0fa23e3c3b7858d02ce06ca7c6c45d0d050f761898f8c80bb01741ee44218a9e108248fc4d9123d165618985949a7f08a469f45d78bae42927d2c3b320193e66164938090f317fc43c414985be0522634c57518d131b616e8c6c839f15ac0e749458e5225127cac32d1f4908e618e823885430cc415045a7a4b6169a07bc03701ed3e361928fb487bb087c1ee47cb8ac61f2a7b9c3351f31078611181e098ab142462a4f4d8aee)) (q (ReplayFast.packedGroup 6 0xb403f4035804e3a0410e80011d3200b41d183b91d4e3aec4368e4f0dca05a414b88251da5009e33e8026806314440ce4027804e38c40008e990062354475983b5009e3a340f08e6f006a00dc874902d1bfe372c0288099081601f43a68fc90eaa0dac05785af01ed013e0188d512012393c02980011d320ed401a80271c6200dc03e874d1f92326c02b4035806235440138e3102de058c74690091c9d00c68748dff00ce00c485b8ea6806310f4015d0311d9d009e013802b1aa1009e0188eb300023a6401683b522a2393c02980271cde45948bd8e8d1da605a42f2807d0e9a3f241b5840908163b2c0988dca804f454472780311d66009c01a8e8c804f000474c83b51d6e1d347e488a91d96198c7678435004d00c6018805d07ce0f440278eba80c742946ff405d8062129c4388ea7200201b485d8dfe809f184c87d84aa806300c4027805d1aa20fac7fe405d80023a648048e4f00ba1f8c7f286f10dce3aec76983b902d611ec275405d80023a6437886e71d763274769404f9d6600c40278d511ffa0f64753834d1f01015e3738ed2809f00c48b28e6f1d6600d60008e99076a00e48048e4f0dda1bc476b86e71d761604769816b09dd00c68748dff00623acc92e9044806343a46ff80312176192a018c7ed005635447468613070e43a480090fb041e37fc727923902d241e41f3819b09a2267406489728057019c80040299d663e047534027a1d237fa000c0271d8a00046a880d72129009e0008d5100620f7c75980271d4e10cc06b8dfe804f00046a8874f079a00c47624001806a3b140278e4f00023a9c0398ff2800300a401a8ec5005639bc8b28e8d19c201240278e4f22a23a0410e805503be03ac84c8ebb02ea079407a8cdf19ca338c1a883ad00ae37fc035809b0006372c04b80a1004e000439a86cb23221d343a584a709521d54421904705220a54149815f0e6e07442469175080a02bc058831d04620be202bc03521a23b12027c029006a3b1484c8ebb005639bc8b28e8d009e3a9c42b8e81200201b483a404f805200d47629099005639bc8b28ebb1d1a05d42f58049079645847ce83831d023b4c23a821d05b2097c100402b806a3b140278ea707964584740802b06d23fa2015cdff006a3b148388029006a3b140278ea722c23a0410c802b21323aec1df90490cd63b3a027c0351d8a013c10c8056809f00d4762804f00af3a0487490d11bfd013e01480351d8a426475d83ad0092013c759885503c6372c76585e3046e015a027c0351d8a10cc82e8dfe806b00a4018839b009e3a0492e8ea70c06017424c8ed300c60f6c75d80351cde089c415884702ea05ac4248e8d1c9e40dc03882ad24da3fda01ac02900ba00c403183db1d76013c740925d1d4e180c1cd85f9006a345c8ba80711d1a11d439c8e4e80c701d4759405d809e3a0492e8ea700ba018c7594075809e3a0492e8ea700c710cc6ff806d00690176018839b00520f6c20e841b1d76372c765805d1cde089c8c6816102d6018c727405d8832107401883db06e20dbc0278e8100f200a402480351a2e004c038819b10ce047a027c03100ea0dc4027802900ba345c737405d80ba1d4442682210c0a00c41cd912680eb01743a8884d044200c41cd80290932237c769405d80620e6c02e84c11cdd018e075804906de107420c88672055017602780770051013e1108031073600a4746888b1cde0794031804f1b9645ec76985d900ba393c04d80e11bfe0e6c759843300023a9c0ba83c91d75018e3028031073600a43a8884d21fa45ec769404f80aa0e6c4bd40358052012401a8227229e39ba01ac0351f463b3a01ad25d1d4e180c018839b005201240278ebb006a3a348a78e6f00c6393c0b58fd10fd21d92031c2ad0419013e01883db1b9d00d60148175105639bc2fc917f0106372c765802712f900c601480491f3a3b4c2ec8035009e018c0188d51022e39bc015915d1fde212c0bf91d91d9621e4767818320b63a9c03a90dc83070f0c1d783c11d763a9c6b78eb282ff045c737804f00523e74769803500623544015915d1fde212c3c5885f04de11d4248828d07863aea08bc0291f3a013c161862122d2124437c403180c600a40248067006239bc2fc916903fe045c04a403182fe3aec031804f006a00a47ce8ed3030600a47ce8ed322ba00c403241839fde212c423864a82ff018c86b802880c700a47ce8ed3009e176474081dd092245a4737818300ba222c7278d5102fe018a0c1c02903ba12448b48e6f1d02013c01a8f9d1da607cc6a883af00563a9c8ae81830f0a393c42190a083e73a0401481dd092245a4737804923b23b2c0278035031a018c72790a10f263fbc0f9806581ba372a031c0490706170c075806500c6008a0eec04f058618840148f9d0df1013e0148e8d009e01dc737404f809e3a32031c0490d2a32dc815404f80c635440278e8103ba0ebc32541dd806a2c12027c0631aa200ac01a80291f3a3b4c2ec8055009e05840c78ebb078641ec8c2404f80c6354402a802b006a00a47ce8ed30bb2013c75d83c3230a082c42582911fde443c0fa404f809e018c6a880290092338467284910d2a0e0c2dd81dd075e0f047538eb3082e0e5a0eec0631aa20154302802b006a00a47ce91891da5013e0318d51006a00a40248013009e3a9c0398e4f03ba) (ReplayFast.packedGroup 6 0x442d48027000200a4019803507f20fcc7598e991aa200b40088ec51f0e37fc037803700aa3a0430e802a806f009c0198001005200d41f983f91aa200dc7468e991d8a34fc72784c3005a00447598f871bfe02044bd816102de372c0ab86ba806f009c0198001005200d41f98e991aa200b4008803d1cb2009c00080371d3200448558ec4806b000474c8011004e3b142ed80351d4e180c7df80291aa200d4753801100023a6401680271d8a0a9c301803307ea11242ed8cdf19c634f40d685430c5221241fe90370716119c2b087c9106a16142858b14806b009c762860f006a036c6ff403580660f3c75d80271d8a00440008e99005235440168f511da6176c01a8d3d08ea213c0148d510022009c76280011d3201446678e3122de21146e5816102ea05ac0208e8d2126393a01ac011004e3b140008ef31d3100ae0298fd30986393a014c01100023a640138ec501c63acc014926700c900a60138ec50c0a17fc0158e808023004476580350052354201ac0351d02009c7628ce119ca08a41138e8d009e39ba014c0111d9600cc0148ecf004e3b14000902f07a500d601380351d8900a60138ec500523a0401ac221043600e46a84029804e3b146708ce5006a013c8188e6f044e3542008c0330002009c76280111d0208846a883d307ae0fa406b8028802300cc0008e99004e3b142ed8011006e39bc1138d5107a603741f48dcb0fca3aca008c0011d32009c76285db00223e8c76785ff229e010c79f8dca806b009c7628e8d202e4102008c0271d8a33846728011000e019c6a882291d1a45340fe85bb0b7a083c0f482a88067000474c80271d8a176c6708ce5006a354401982290442089c7468e811cde00dc0258eb3009e3b2c311884b1f9201b2027c5f3240e07ec004800704fa08442e281e905520832025c04f1d4e009c762803700023a6401685db0fca30746e5884b00963f248198eca809f009c7628221078d00ce02780011d3200d46a8802d004e3b1442687510066372c02b8eb31f0e034c6ff40578bae00ce0138ec500023a644258fc90066421476586771d65013e0008e99004e3b142ed905b0c523a9c0138ec50c0a442a025c0271d8a089c0988e6e807b01540298e811f8e393a01bc027033d00d601a804b1d4d00d688580271d8a000474c8605006a39bc01e8037043e3a3480992811da63b2c0258ea700d2038c04a8eb303220d9c75d404b81ae038c8834037806e3b2c01a8039a50239ba01bc0011d32009c76286050bb6189c4258fc90066019201ac0271d8a086c01b884b006900de0138ec500023a6401c8fc9006e3b2c81990e2806f009c762821b00023a642ed86670cee3b3c7598c8b00b6372c0688dfe806b00040e28e98804f00d46a880571c62009c06b8dff006e062c071804a806f00d46a880d71bfe0fac1ec9080804f015c718804f1cde00dc01a8d51004e3a040008e991d1a085c0318ebb00ba0f6475385e700c2393a02ec04f1cde009c7408e8d042e015c7188037006a3544252805c80c7013c73780271d023a3410b80351aa2015c718803b006e0fb415f805d95d6393a02bc0271d02013c737803700023a6402b8e8d042e0a0a02bc037009e39bc0008e990de23aec1b687e310be11f43738ed304e616aa027c035231e354201bc0351aa2000474c839b006e3aec1cf87631d4d00de1cd80351aa200dc737803d009e3a9c034861126ce0252027c0351aa2000474c839d1d6619a406c8062806f1bc4746839b006a35440008e99006e3a9c1ce90e2806f000474c8039004e3a0410b80351aa201a443690c30dca393c7188ed302ca039c2409122806b000474c80351d1a1cf43358ecf0ce63b2c31c80011d3217840138e810c1200dc01a8e8d00aa00b40ef834f19be338c02791651cde086402b8ed308f632747fc8ca90fba1f9c0b588430e621d0410490a70d0e07d411f92f50f66148202bc03520e5013e01b80011d3219cc76585e11c6246043f38753004e3a0402a80011d3200b401b817100f900de3758035804e3a0402a80011d3200b466f8ce3043a00d4737804f006e1e4c3ca8fc90ea21fbc66980811d7605840b781691c62393c075886d0f1e3a9c769904d0bca15841b5909f07fa150c23c81f0809f000474c83b520e100de0138e81043a01540008e99005a00dc02787e6806f00d473780011d3200dc75380571c9e21b40398ebb1fd632747598ed30bda0a1c7189111205a102c6e54057806a39bc0138e81043a000474c91490c123b3c3318ecb006640b46e54037804e3a0410e805500023a6401680370fe2013e3a9807e806f009c740821d208e0a4c64f8831006a39bc82690570ac201540008e99005a077c66f8ce30bc21a7c1b584670a860ff401b88290e9a1d0c66984ba806f0ff42b08e4f03ca000474c834f19be338c23383630a8620a43a184bb194e38c402e80470e66025c06380031bfd00d60138e81043a01540008e99005a337c67185e9006a00dc3a6874b1f923fbc421903719421cfc10981f50a860984135804f1d66015c8a98ea7193e411c8268231052a119c2b083fd21b5015e0008e991086009c02b86651d9601b601985d680bb11a40748c5680af3a047678d5322ad013e0008e99004e3a0402a802d0d1622a46e58ecb0cc6034c76790491bfd00de0138e8100aa000474c8035043a))) (q (q (ReplayFast.packedGroup 6 0x45e20f3c8a303ce222211ec65f1bad08d684b85a71f7a18fa10dc89d128607fc465420b8e5a06b2104c2091181079628081e483e7451c24241e589f20794202872d20aa0d3c1a88ea903e63a6a0f2c21b09ae1c8428785011196079423181ac8413135c104820a8437135c28784f9113a084e0ff89428417143c44c420983fe13e449c41ff8aca05a4092935e83fb1bfc1aa83530ac61f1c64341f5828624920f9d00506fd07c618b82d3219a32b20cfc0c9033d0796459893d03ca22720f3c8c103cb0d3c1aa854501f640ec94a41e381ea03f467e890483c3094c0a941dfa366159c3e341dd823e205c25c41d1901e12120e2c54b006506b62b8854d0b45067e1a883530ad23f8c0e6418b8e8a10fa0c1d167082905fe0d1835506a6149c3c181ca82eb024c0ca41718a163ea20b7d197104d05ae07d848482d30d541a8812d0971057e2ba91c482af0cac37f8231062a37820aacf431b560874797414f829e3d6c1d18f68829f0eec1d78f4a82630cb48fb411f86a60d543e2411786de141c2a781111a2600d47f3846f08da018c05b808b022b18c41fc40f78c6e11541fc40eb8162442405140e9862a3ab2008c5ef0c76010a006c00d0021036e0068fb481b300343ce40cf801a1b1a045c00d011502d600688628163003425940af801a02d2001c00d000502860069344813700343484099801a237204bc00d11a5020e00686a0810300340a7407f801a233a03ec00d05dd01de00688cc80eb003435b406d801a22e2032c00d0229018e00688b480bb00344564051801a18aa027c00d1079010e00685d28047003401140418676083a01ac4210a6a3f5200fc1b903760bec29481d68037196c76a4015866a3e5a006c8d9001a005406b86670ce619dc00f4015801a19cc6fb400d8036003400a910101ae013c014c67b25a1005601a8029001a17442e581e70cc200547984035801a038c33e804e802b00a400685cb03ce005479284350862383479080d71fc218dc0274029801a00a4061803501c617442e5801b220219840204029803600340f381e500a24e24027867b0cfa19ac02190270051014600685d10b96079407180d71c12440410b821b0cc2384c70e867b00ca00a601486f10b4900d6006804f0cd619f401a8051043234ec21a8dac80a3079470484351e11013e0f381e500a900d60f381e51e4a398c10c8d9a8037005400d80cf009e014433b803480a300340284055a43e015479682191b4d0156113821b1ad901460f381e51cf9013e00a801b019e0034339867d0cd637f4020ceaf086a3b2201ac667003f079c0f2801e801b003433d867f0cda1c840f381e5006a007e6fd8e7f086a37d2006c00d003e079c0f28e170de2190200fd1bf001a079c0f280410f7a007a020c041005200340f381e5204e19ac320401f808200a400680150036033c2e581e7003e079470b86410dba19ac31b900310423f840af8dc9009e16042558940809f00540f281e70c8219ac00d80cf1cca34dc10c8e78801b010432281e703ca038c06b80dd009e003402885a50052440431b80631bf623b42c082371b890146006804f01ae038c32285d10b960fb41f186810ca6198488088c90c8a0374071842503ce07946fd805d11da371c11a8ed111f100360068015012a477400a800d012a013c028819101ba35f411b88ec80a3010406b8029220200542e5864500a23f4c06e80e303ca01543358063095a23b444f843d114d018e06e80d703ca23144748ccb1b69015688085cb002a3f4c0f381e51bea37e445e80c911ed01462e885cb001a005402886610ae61afc02a8fe1012a13fc94581851c6d01562e885cb00a219840718055243a0bec35f90210ae6035c880866b01ba079c00a801f03ca024c27e81551c6e1bcc2688dbb099e0b8c14288190a56070421288b11bea01746fd88c51b8e16044968d8b1129013e06b80e3008219142e885cb002a079483f804f00a21984335857320421afc0318fe11032024c27e8e370de60b8c14280011cce017473282ab1c49018e0f28e6080ab003400a85a509f613dc04a405181c61a0400680150c6e208404a91dd0051013e07180d703ca3be4731404180a20104335804e808319140f28f0d0082038c06b80dd1efe38846f88237081e238c219842500aa3db2028c1e700a2038c06b80dd00da018c70c8ded0b623c9a031c0e301ae037432281e5086a36dc031840f11c610c421280551c2901b60f28e63086a382a028c1e703ca00f433e806d00a210d401a8e0a80a307940f3803d00a219f403680750cfa172c00a8fe10de22b2c4708435086208dc6f280d31c2901d60f281e70c6e00f2038c31f118501b60f381e50b92398a032cf7d1f1210d470f40639c3e08dc705406186263b6202ec1e703ca397c73a821b1d2d016e056823d1929015e9148e3b1ef60eec6ce40558b962062028c7911e363bb410c8d7a809f079c0f28e711d8e086c741404b8a161692021c1e703ca3cd478582191b5d01060f381e51e6e3c3410c8db0807b239469c8ee304423c1a01ac0d7006900a6014894c8073081470140378cea4be201ac1e703ca3a5446b40338ae2116400e402da17a0d1a015c32711d64ada014c953123500463508010804f325c02384a0802315444568f928003009c76280011d3200441dd8d510766438a008c0271d8a) (ReplayFast.packedGroup 6 0x65208ec11d2482057e08681030555046e2278588813b15d464c846b0aa2069c08d8f93069212740dd86a705f60c0c1bb868d03ae0274036411b8aea11ac085811b04da335c0368023071e057a136c57508d615440d381d503b2255c036830b219507fe146871083c708c400a411d828648f4920801f060a0bec0668349262202c2068c0d1128609b41b881690aba1bfc459891d113a1c8c08e89330a7e0afc16c81ff1196241416182cd03c2242208ec32b0e4615740f1893d071603d408e810b023624141898cd505a61f3c3e987d7257e3e3c3b3880502f2162c093828d119615d415581d48717154c89088ef1252113c2c5837f8eb621020f1c55303c60dfa1c1c34f06aa14f4242426d923a0dc40b487230aba1bfc45980d112860e0c136893d0a7a0afc0ff88cb05864862136c4f5229632cc64c8e2f1d7a08044828e650dc609b474443838e46157407a8111127a0dfe1a783550a7a32ec491437181a225541b4c36912390db61aa83530346157c88e4369928609ae35f8033129e0d441a987271042316447f826b0ca6232c2ad80c9088e3e6c0e6418f8d7e395a0a6c473029a042487841638cbe208206fc35106a6156c22040d19166058c0c7811118c206f490d82fd05f602e405981f30066253c4658559094e079448482df0276064c06880de827704ec0a280b081bf23bc48280df226e41fc0f788da83e7457c155807f03a5063e0b1818f03e600cc1b49313129d0da6019834f06aa0d441b480f5021a040c465894f127a0aac15b8485220224244068955102a1ac4987436b855625421b4c93d0066253c1a788cb126624741b580a5017202cc03f909711fe2554177836886d70d441a981bb0372007c29482fb024e0764061844d10e90da641687cd236507ce0c7816906d207cc47743698a7a14fc49741f3831e05a42b281f3106a24cc1b3c44d0b0907ce2b281a306aa0d4c3e481f3069e0d4465e8cc519a231f48ba83c919623b7c11b8cd883e70d3c1a880b9197a331466883c906fd063e0b180330aa631d405e8fab037e39cc05f82fd05f6253c0c781f283cf06fc17d82ab03a6255c09f81e700fd0aae06682aa856f490c17582ab8196008a0f9c55901ea0d3c1aa8351119624f448e80d90a7a12144aa82ef101a1bfc15588150d5e1ac425c8909024e0b7c15d418f8ab203d4253834f06a2068c49e81f3197a331466881e507921f840c782b7121107961aa835103c907ce1a7835506a614f40f9416382c622721a6c35106a610fc3ff858485e30bac19c855103a607640a58531016203ac15442eb819a48e215fc35506a6068c88e42ab8ab20d541a8930f047e1d0c178921482c7058c45941ff86aa0d4c2c382bf106a0bb417587c882c705a40ff8163123a24f409681270556232c84b82ee855704b4465855905560b6429f8127069a074c0ee8932869b04bc19c890885df1c8c4aa42d986260b4c15fc35506a63bd417882f3223907fe15f816302d222cc0ff872106a20d542ac84b9103e1eec48e8723127a232c4aa8c990aee47f462c890525c2242215fc91d02d20d441aa855909721d0c41c85870a7e058c45981ff057e24f4465893303ba440215fc163127a05a42ac835106aa12e4459881f0e92255419580210557326448241ff83fe2472154c05d20a10a4e19b881f0f06317a0f3c53101d5077606681e6826308c4098416382c605a6019894e82c705a4155816308ea129c15441638a7a158c37f8475094e16dc1a783550b6616b42da835106a60a4c11f81dd101a121424180fd02ca058c88e870b0d36217442d88531096192415f82d90736188c17783c9079a0f2c6cf42ef85de36341f08d8e85df0f8c1f28f6285b300cc1a8851305b23d946c6803f23b10b6616c8da31b4242a400391d885b301a49a784d2857f00cc1a78351057e144c7ab8f471b0201a485442bf869e16cc2d683510736188c15f8f471b020f647a942bf869e0d4415f8f390de23d2215fc3d707aa360a154c033069e0d446668cc1055232e2155c169089a14f42b1834f06aa0d442c28835106e210440a8293101e1d2425c82f105d612140b2891d052f1c8c1a2416982d20a5a154c3c90a250a9e1cc8ea8852f00cc1aa8351129e25544658559052e248c41a881509720a960939096852f00cc4a7835506a21c8462c86af261e207c3dd891d24d623fc48488db025e0b3414ac205054905a6019835506a6068c2b2812d02d2207c3a1878303960bcc414853d129d0a4e1aa83530dfe158c3e4423f86aa0d4411f419f8666067a147d20b051b10d463d4033806624720c5c18b104d09fe1ff804283bb0d541a881dc842744048678f4c83cf032c02e8e72806747740198463051a09fc2a5922305260a3c109829508ea079a14ac29308c609fc2a592230426479c4604293838a09fa104c50111f5079609a8d0f024a12e2019c1e5112e152c146888703420d541a9872d23da475c019890f1142140444485570dfe08242a287c50ef64074447428d913a0a34147c4d723ad0a368f3854d08c6488c0f28285051a24c40ff88be851b15342319055017a39cc3969227121d0a16231820a850712bc644427f83ca24ca13ec5bb000e0e0211ec72b072246d411e41df8dfe0d541a981de84df41bc26686c3051d07960f291d684d70c9c19488b684c30c9c0f8423f823e)) (q (ReplayFast.packedGroup 6 0x28b2246c4f308d615cc35f8dbb08ff1c9c63b8faf099511f62a0853d145111ee26784cb028e437223cc4f325f60d3e27986c3069d11ce33f8e2288d32f9c62692cf148911662ae934c888f19fc75e443796fe0b145b9426f828615d413743bb886e0eec1d08d4c87773a841dd8d48886f3a4474b83af1a8d00fe01f8049032910ae5e88a3301fe30d2210cec31cda3a9425f8d4e883b0324919441b8abe4c6a0a4cc231fb2052214bc32b106a21046408749052d078616e81e08817102c65944198a56451220bc64300851056226931c8817473c8a54409865633521fac40100b90f2e1e5815487e3108c473842685171b3c36c828a87db3d7c7d285931e890fae19583e9866a4dda1f3c6ad0c5e1bca0a7c14f0b9d0d3e2358083069e0de424d40a38a5a028a00cc01908e6466a1f2c3130da50f660a383d887c714fc62243e185a6139477a43df8a7a14fc558429f840a0a7a174c2e904890f6e235854f18a90f6609e802287af0e3c1f842ef866a0bba091c013000e048a1eac9cd09ca3122127c6531da906960d2824f02ad09963cd8313064e08c413292f487a71d8400241fd88de07f21e8c0fd02f10f3e42083130dc10f3628188fa87930d8420a435586560d521b6c32706d90eb61d683c8879708a49614033a3663122002c03300090f2601985b8878f00cc43543ad80661cea1cfc329064e29e21c5d01d17250e0e1f786191a550dee8bb86951ded0dde1af848286e30dbc28280f686db0c945c2436985ae0b4c5704355864e2ed21a9c65318c90d462a08a3e869b0b347e0430b825612d20f1c65b03c50bde061923a85df196c22691ac85db157422683fd203a032432d91b885b3113480d42a7889a0a8e32d8d9484d70ca4997901c804f07e48ce802683ff14fc88941fd82163f520fbcf8f10ee07fa0efc7b10f3e0c94102923e83b702c4703419f8a9e02bc1bd8fe682ff18640ed403383be00cc4aa416983ee45b2019c033212e1c9c0b48c58806700cc4654169833e0d441534033923a00cc0b48541033e05fc1b682ed0abe0bcc812417f84d607f40bf816884d709ac4a1830b03f909ae15182ed09ae05a42af819f0066150426f892905b21dec7c7876f106a06d40d98589014a03d422492d704d50b66151816909c2227425382f303fa157c1a881cb1a1e049c257890905be1b0415e84971a350a8e0fe81690abe00cc2a081a106aa0d4c293878305461384687889d01b62422151c03303420d4c1aa81690a82157c293878303fa250c48e858d024e36ea135d113126507f60ef895483eb1aac95c41df82d215740cf80330a820d541a9924f106e162437f81a1223a09ac3bb81df03ea224416c870d195a13a448c8903121a1aac95c844d1221077e0b4819f00660d541a9924f0fa2077c21b81690aba067c019854106aa0d4c92788370b121dec43d828f1175077e01981690a820d541a9819f0dfe06842ae911d09ae09ac3bb924f0fa2077c0a08597033e00cc0b4854103420a8a0fac169033e00cc1aa8353249e1f4421b41df82d2067c01985410342077c47981690aba067c019854106aa0d4c92788370b12113c0d081df11ea00cc0b48541033e06840fe833106aa0d4c37f855d223a135c1358777249e1f4418b83451f160b0c07a8e3f03ea065a151c1df11e909ae01981690a8206841aa83530dfe1574293419f833e247211fc44f0b09076e7e9839900de076a10dc6f50c6a346402141e581061bd431a87050085067e3908169033e0ca419282ef119649ac484419f82d21c8c135872102d21c8c10d80330a82067c177893d1286227426c823f0ab2241417082a312120794465902700fa194c354834d089e4a8c49442a3806605a42a0916b2096194c494844f069908fe0b48033259e03fc3b888110705067e0b4872312aa1c840b48723043600cc18b8943113a036c484823f1eaa2414126819f0d5e236c96a88fe833f05a42ac872118b2232c47f81e50b02067a11fc2cb11b5086e0b4816104d6255411f8943059a1384484926b043508fe0b0803302d215040d0835506a2250c27085590436316493586af12124c3c11f812f103e0bdc3dd82a284d709ac4aa434f8d861ae40214349864a3afa068c317026a15946ef4033806603444a742bf8102074a08fc6ab0d91045e64b8d5481bf0dbc07b40d191660afc2ae86ff022e03441aa8353127a14f427284e309b222744948943023a024c46581a3023e1f243bd88010fee037c49980bd08ae03940618c7a81bf0d3c416844d01be0294061846101c90b6648a84e511210afe08b80d112aa05fe49e84d906d1045e06882d912aa05fc4998349113a247413581171286137c494417f8692227448e853f04d6036c4a1890909be24a40bf8581057e425c09f81390162486a15fc34f06a6232c687877b0ff21054052921a82ff24741b880db12120c9413589430e4e14fc1a782bf119604d4674817e86e315642af89431d1e232a1a4c4e106d10c2e135891c85b3034416c88cb123a1c8c00b88fe85b30b644a184e109be2274494921b014a2474391855d069e045c499853f22261fec41642d989ae027449484e9113a06f417d923c857f1c9c03e83751d35036619e80d883e706f490d82fd05f602e405981f2822f115408b41e79ce602f42a980bf0206079a146c10f04aa48240588147010e) (ReplayFast.packedGroup 6 0x446a151c327064a2e02094c327065229d2023c32706560ca453e400f8252011c007809d889e30ba007c1290546003c391809d1889003e094800f17520a8c80e80171f1e1f3c2e5809d16c1003e151800f025229d42f085e78056298a2f0c129001e2adc04ec63709fa15cc35f87270e2e1bcc37d902102c619742d982e2801f04a4151800f0e421c8c8578c44801f063c2e184fd0ab617842f3814d013a3114989800f05a60c4c77a92bf09ca196c5d145e78ab64c942e785c3175228dc6228dbd0cb62f5c95f81e10bcb0b345fd45e193322714015898c8b9f0c5c51b400f97a62dd45ec84e5001d170e193832b175512962a083171de9116616685c286c711342278c0885d31c9c1b188208547011c122c44d182d072e1228435048504a62268046815311344d64047808e02a4390812903961c8c281899f14f62eec19488212042058c32e8b8909a604ac1518bae83972e5c094c0a9008e072c3918129188a2b1c4e8855f0a7e0c9c391901d0ef63e3c3b787cf106a16142728c4d05d2291495583c717cd0ba63918c9516e104a619387210ae6408409482e90d7e20840b1865d09a64c4c22c812b096a13942688c3e88b313445fd42e9a0424c8c54a882102c60b34329865d09a6156c55d84e50b0a20d4420879f0e92295c193820505d20d02094c57312ea04a44e143c785a60c4c1a041cb808e072c5518c1705da30b20e5d083008e02a40e587210ae61afc4108aa30abe40742688f8f106a161427281630cba134c609436382c61974269434b992a2d42151c4e50969072e4b689ad03960bb44db41cb8ae625b439081298d7e1342054c047094e0d2c15184a50a0602a44cf8a7b0abe0ca42c488410e9200845dd8b7b17524aac28184591b2a0ca42af8589106a3e3c0e58129263a016480f8837094e23f45d78b250c0e1bfc3fc81a307fa031432a87c50d121ad41b188650826191c1e340a98a0602a453d855f0652162441a883710823e3c3b787490396173c50840a9934202a44b443d385a60c4c95f41378a8214fc50540a98652157c4cc888d12b614fc22c8589263a20d441b88411f1e1dbc3a481cb1f164cec67380e700b204dc01780a907a512965cb82a38696011c151853f26460d9600b8c4485470d9415183650696011c2528ac68b9f0c5c7c5816524bd0d961a5804706ca14fc54d801718310d961a585cf008e48b4777858886c70d941b183ac8b9f011c1a5922d0b1220d443b91b315490a9e29f82a68697173c1a5855f065217842818589106a21047c787490396049c4cf8c6f0042178e5c48c6d16f517861a585cf0ae61afc2528519262611ac6dd84f3024e132c1c380c903910d2e0238ab5008e29ec29f85cf008e0d2c42087492629173e02390830b9e2654538855f0b1220d47c7901f0bb22df22eec9ad203e2faa2edc75d0009173e2e785d98e4e40822e7d083008e156c2c488351f1e173c2ec901f1545176680e8a8e8b9f26b44b6853f099b0ccc26645c58a7e14f44df45b9a6ca2882023c0470b721c8439185c5215e2eea2e2c0470b721c8c19385c5188a274429f855b16e20c542e78a450bb22f9c16983410fae20142c284d709d2139461e809d1899176639183270a7e173c0a68a448b9f324c0f885ce8b8b17142dc45d1846243fc3d445b9808e16e40c78ba916be00ac62245b9808e17440c785b9133e14fc2ad911310821d245dd85db065633540f08b7a8b7316e4193814d0bb1176e5928b89062a49522ecc53f0ab60a9c88988410e9200845f345d18ba228442ebc53f0ab6444c41b876f0ba7325459245d1864e3b7429f8ecc8b9f0b345f381e1180d172e19392b68b870c5c9664047982e063c2e180471859171639090ae8b87420c2e18b97182e156c2ba818f0b8a11ac27983fd145a30b45a78c950eda21dc7e785ca8b8b156c60f84e50b0a20dc3b785c51459172e19a865b0e2610fc35791de8b8b4dac64a92931691170e4d689950a7e063c4db83350cb63f7467945b9a49205342dc406d80da075a2dcc9a9134627442dbc2c5062637ba1f4c315207109b601d80e4814715442ba826d0172255a023d249172e196c1f4855d0aea011c05c80b300da2d3c0ea80c306d5011e9248b970cb60fa42ae804701860dac5a74047829a49242ba81d903aa028c17d815100da06e4023803b01ca19f457e82e3041a35521b5c231255905362ba814d06d602e405982ab00da07521b5c575029a04641b5806d0556028a2daccbf2365046618f81190371028e0ec83070146255a2d9c6a50d52010a2d8cedd09ee41aa0dad36b036916be8348ef48b5b39741008e848b533a8c942430b89ca0c2a2cbc38d0c661b0c30f45938ab646f22c5c5292119098e2b982628ad3398c2b48d7504323c522b4c2231acd14de34e8537043e49f229bce67042e39ea0aac155079635ec1108f1a89171c1c24545339d0e352c10e8e768a4f14fc4e145219336138c4cb45038a7e2ea227dcdd3259d13de18d8a2c89df1504271889a87873c5c31b8148876f0f0c1db8d7e89d713a425a44d3810612ba268c3fd019222ba266c0c9083513060649260897f1aa431a86fc896711ac2658073210d12be27986bf0e4e1bcc31b848c895b0cac1928a968957156c1fe844d08811296064931c80bf182c02f449b9c02274a248ca9d14fe4b3c4ed448f8a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ac040800f1882100c99190830b2a2f5a201c711106a3e3c2014515a5ba09a2275c269001e15ec0f2c72703c9100e55a836da6be305a1b3c4e10aba0cc435884eb0a2e3172134c081188a003c04083671882138498985170a2a0db42018ab5182e1c8c1348bd7191a2fec275cc87025e1b0a134c723001e02046208f9900ee2fea133c69704d2099c25082011c69100e0078081188213840968921066e3e3c63187cf0d622fec6468bd70812305a1b3c081188a100c391836688070d9c040800f18821c4442087491a0a2c2a1b6d32506ce020434883670102003c620871110821d241b68b610b962eaa1b6c5cf0b1d0d9e0408c1685cb003c620808185ca020400783670806113439090270ca614fc935836d0ab21384305858489770b34258436d96d22ecc1b6855b07fa1742201c36705ca0204390800f089a100a232cf910961100e29f857b0806156427085e10b0a29ac420874908ca29ec258c3151e75119616982cd1516079454a440396d22afc5d983150652407476a8f8f0ca61f3c8b586cf06810d9e22682e501021c8c5dd808105ca003c3918c510d0e0c54270853f0ab2161442087490af60c9c1a9c34102bb0b5c0ae42f3a54a20d214fd0671992184463640eb81f24aca040c2e50e420204075926b001e409c32e86530aee0cf4381853f212e3ef4201829f2202169c0618551265a30942ac861706a50a7e04082e50e4203ac813865d001e49ac62c817f212e3ef4201812700ea1abc2bb81a90e0614fc2bd8c250ab213841b38635106a20dc40a876f097a12ec23285390aaa0e2414f846106ea4df214fcb45192a2892075c00f05ca02040758c250e4215ec0f2852509622a8a075c00f05ca020407582f30a4a13842ac853f096229fc5478a71089a09342c288350f620a7c52544b189c214fc226931f09690bce07587210d8245ac329865d0cbe2a8c27085590a7e04b41fe844d0c620bcc2c288351f9e205421f8fb107122e445c680830a0a24aa179c1a30ab214fc1fe844d0b0a12d441a82f31f9e12c2075c53f153e03ac0ac8bef02560cbc2758c0d08c211347234525825e04b454742b9889a40f20f2c25306761b048b5904b05ba197432f81e50a260ae2075d16b0ca62a7c3188b928103003c31980eb010230b46128c99183e2fcc09786b118b61d0c43e92bb0cb62e5a178c12f0d623ec2075c08105ca003c5e692470d0e309461684e117e604bc2f486b10f661ee440e84bb0a4a188c5cb4081985a18cc34e82e5089a0ff4343800f184a1384923857b172e01dc1758339066a08c432d87a90186074c0ec814b0a5214c405880eb004606ec01d80e508c219bc2898eb880ef0bac17880cb00ee0aa402e82fd017202c404091c88d3b003c172869d02da1b24616469d984e1a7454f463385ca003c923853f0d0e28b46128c9509c218ca39bc1ef234d1b26270853f025a0cdc3234353906a0d9a172c00f05ca0d4c364873718ca194c29f87310e22182e41a8fcf0c151cde364853f0e621c4441a8f8f26be1cd653587338b9629ea398cb690b962eca388c5591a3d1b262ad86c88e0b0c9c01046f98c3a3252375cd0f166d0d4e172800f0dd6309429f855909c2161c41a8fcf2202030c1a946eb8df214fc37546f9801e30921a9c3530b250a7e196829e8ddb1bbc3768d5a899b113426646eb972e1a6c55141ff8abe3bbc0ff46e581924c5a370c72723f91b6602380208da72d0c2e58b8a8d3f0c541898b3485cb0b9434f800f0a7e31442ac84e10b0e21043a48bbb0b962dc2365ca6d0b9629f2172c69f0d9614fc2708c7910821d2419592b70d3e1b2c270853f18f221043a482a705ca0b5c56446cf859a3002365c69f001e0a9c5d9458f89c2163a364c7d7100a07fa363c31303de4b2417a8274853f0b3c14f46c38d62478235dc4e110dd1ae68f28c86896312c421f46b7889a16d235ac44d0d6217aa350cc872366281234fc53f001e491c61284e10b0e20d443b8c2d23662e5a34ec2ed172512c625887c88c33186464a42b98df60aec8a882b88d370ccc6d946918e463112264c2d309911a36192832915251a2e194834c82cf420c9c28bea82cb0c5c2a0855f0652059c2c38ef502ca35a2264c2cd177d130e26484c30de51a1e3438b7087a30b241e842638ca6098a1e7c3cf03fd1a267ee89b68d0f1c8c5a7466986564ada332cedd068d195618a8b7082db2a8c3918ac682cf0c5c32a816724be1db40b68c848cab3e2c18b816702e6497a325c31513a90d2e1a58a2e8c8f113425a462b8abe18aa321c8050f4d18fe196820526150056064801485df030c177463b8cb61ea231cc6530c6118ce22693868c63157c7c1462b89ca402a314c4e90b0913ae22884ea8c4f130c8594295859e0a52311c3350dfe4c1230fc65b089e33ca223c4471d5518762ad86199f8a07fa30bcfcf0b25184e4bb84e9155d184630b90fa8a43148427484e51735183e2308eb48c1b156c0ff460ba1fe164a180c31516bd05960b2830087970b0c1e541df8596077a068c32f01a1076e00581da82cf15040b344878ab2121a2c9c44d0b25134e0b184d28c13136466d45e9866217a227bc31309ed12b619484ac82c71c9c0b14607862a251a301c33d1f2917fe2fa868c885b159c21644878a7a121a2f9c3291bbd17ae26c8d888bd304bc6f545e18aca) (ReplayFast.packedGroup 6 0x4812151c3b1076e0a8a1d8c3b1077a0efc6c146338c6608cc329866b239a1c62319c67324c6083c3a0461781ae038c83f44179e8235e41108f18860f4dc46cb42bd8d0a017a13ec73d0c662bea11bc6f307f240d49b0421988be0af2020c27d0cd617b433d867d082e010431b862f22d620847458c3b041e0e4411b821901ae41fc20181ef060d100e39d86cf1c1d08de5848a5515de2c4430b83fd080508662b493890ce21b3c11b8dd5043234c2367c44b16b919c66ab83a91dc909f633884610cfe19bc071827c875f0ebc772427da2d6208413e46718eaa105c02086710e4e1a0481886ce8ea742b4731467180821c9c3388680882f105c3a9866b22d51d4e20b87530cde45aa3a9c7530eab07e489b8009000e31ca3a9c4170e4e45ac81086530ce240c406b907f0dce1d3c6fa875183de1cea338c65301ca461c38c4241848219c23a7cb3116f23b54544474d83de398c3a6807b1a6610cc6ac474d95563b545cf474b96ba2acc76a8ba68c5b398c90f840f1b9a37441108d2e882f0b8c20b866b0cbe19bc3168093010e06447f0874c8c5b03943a581f9001218b23a5d1cd0ca61c62183cbd508960c1a39cc44b1cc51c6632086e795a2295476a8ad8882f010439388210466118433e80e304f90c1e5ea8b7915122f0487b8bde84fb30ec13e8741040207ec1dd85bb072109f692e820f041a09f41dd42338e4e1a0437386dd0c5e18d438c8717060a0c1c29785310466105a044c08f0112008a020c73924c6199c33a80410e9605848b582e28083010415787188e97016c33a86730cee199c931873910421d2c049808703220e5c3a6cdf918751d2e33991ff0e83190458a473f90e6398a39ec2d505ae2f2a39dca6901922c8a39cd2630cce45ac10791ff0ce61b3e29b8b148d9314c40eb46c385e2467c95d41d581a64402079d24104aa0aaa04cc07f0a5614a40eb81d5060a0334155809901e50bc62b182f08bb7196c2ed42898512064a2e7c3190462173a34ec201260d19c63388ad8820f096408391c88bab44dc2ea468d8fa212c2338c43526fd013e8d88425009e1c6a319c2d315c5185e0648ad88c230cd4909460b81921a4a15fc339057d17a63cb822e8a2f145c25c4429840247fc21445e58126115c0724265868640e41958bb883631dbc9b681b10a3609922eec2310b9649dc96445dba576200c26a426f84de49022e8c24d0dfe1d643e1870b0f6a470a2e7c65b0f951196232901c805b0ca401645af83de2f522c7c6ff08ce1f1c95d457f86561dca17bcf9f2486155c17b456b814a485a22cc31708b1065e284921b022204ec0cb455581c2398a2a3c087004514e6049851126951496904813b18d914566ed850905c2024c7d04031812600c2082c1050226008a0e3cf8f038d04062ed81008a0740e43e7879f0f62180a1e4c54307fa112c1e440158ad608c432d801489ab15841fe844b22e101b62ba806c893f0c9c24f44c993060b2c4d4449f85960d02203c32b21b1042618f8cfd021208e605881be80b7273c231849f0ae226d44c8899f13860c9c11884c913a21bfc396905523ae08240d685a3137613e44e389630a760d844e581a100b6325464982390ac6119c3b682c313461f2499984071d25132639591ef204e44044b186530186349c64a449f939e26d44c8899f138625d4194849f0036274224fc94523de26a44b18c930596260a22cd2cf05a24332201c44b19ed0ee6056913919290db6168925e869b0c9c162824d0ce212c211cc547015a08e46494301858a09340ab42f3a03a0b1423242c98fb247a2152cdd31929034616280d085473d3c7b883b91b3108d60bd82690102003c15182a5046a0a2c5eb423582ce1c841348c590d5e409c007808118822fec0bd82c9187e15442bb833d0e0608d2164c12f09c2316c3b583d0854b0a8c0078081188213842ac817b156a056428a81a306021dec3be8f8f0e8620d41528bd71932328c9898c3f0b0a119c26a891e854b020455a82a317f6003c620855906023e3c3e782c9182e2ea42588b5e8547003c04081671882156439082690af649ac8fe81e520ce2ad4297852917ae194c32f865d054614642bf8c670a050a8e1b68f8f106a1f3c3be876709c215642c282a30d7603d407e8c3f0106127c282836306520f1a151c2d3182d05ee0408a3702f609a40b3872118b21abc040926b054a0bcc2e782a317f62ea45858295859a495c14a42f38102059c390826902f649ac62c82a50d5e2fac5c7853915ea1e8c3da829482f70bcc00781590102310455a855909c21454180877b02f61dbc60b9295187d0c069af85dc82f7392428285410efa3e3c3b388350b0a05ec72185e506c505ee72482c30de205ec72583c1185d0bce1348081001e15ec62081e5156a0db43bd876f24a62f5a172c2f30b0903ae16480eb1959059e264840304d2020400782e502ce0a2e18f8703067a15dc84b925b22023ef414c890b120e025c04f9027051634920b3cc410ab213840b3868d17f62ad4180834c85cb0b9499280810e2221043a48525146e116460b453998ca194c5c78b470c7e2bd2292c08108062fea264c4030102003c620855909c2305c2649069054616bc1a2851b0a3a140c3e88bd717f64c145af4515825e04b4549416782ce2a6a275d09705d644040a580b10233046415544038a2a)) (q (ReplayFast.packedGroup 6 0xe5c02b4225800e002c94c805b20ee124a106c1ef0709019e6aa925d1dda398c772866d08623baa012c01100821c846d28be316da07bc012814f00ce44dc06b80e320fe398c70286c5215a1bec92e8626829f0b44614406780822f8c6d28b6d03de00440338461022e08040fd81f90b76001c7f08056822f35547738d5724ba0ebc61d4067808200943908011022e08048ff919d03f2465411b86810dea001c3628066822f01040088025006e016c6d28d5524ba045a01bcbe31b4a2db40f787211d4600dc10091ff03f217dc340800700cf42a402bcd73187500de6d28d551dce355c731925d07824d1c61d40259d160092008c0410586004403c80370c42015c5f18b1518522b1483483430faa1e5c319822e806f0b0c020806718522b1483483430f9e21dc1c280410022035c071806705862f8c58a8c29158a41a41a187d50f2e44dc03c81ef045e08ac302820305862c540f78e63006e053c61d8e710dde426a0a7cb1503de0e6c0a7866d04820df44059104829f07bc1128f0a80cf00440718721029e40c4033868124c608420a7c041002244dc0718be31b4a2db40f78e6301ba053c6218e69081e36e20a7c01101c601045f18da516da035c333913703de0eda008c2c30082004433e867b0bda015c5f18b1518522b1483483430f9e1f5443b8797029e18dc106414f8bda188416186f10c6e18bc61d820f029e17240f78b23167e081411683bf1e55053e7318d63077e3c0202bc62105863694012863705be016c6148be3158a41a45b68c3b03de0d0403d85e90fa90046161804100ae46541148be3162a00446148ac520d20d0c3e78877029e118433f820d98760b7c02d807b25fa0e120a7cb15055a4654157925d040630a414882df00b60b0c5f18ac520d20d0c3e787d510ee1e5c1c281ef045601ec61d83f70dde1ba477e8f111ca60af478740118452015c92e801105c6083c8e6820d0b76001c12e84610cfe30ec1c0814e84bb1a049a386ef0cf230ea114c057232a49741618041004a045c16f805a822f01045f18da5022e11845b68c3b03de01ec6a0411798522f8c12e83f709fa08a202bc01100820ac402b8117040207ec0fc85bb0b7a001c1878b1505be016c72286ef07f230ec03d82a3060d045e16182b1162a2f8c0088041022e1b9c33f8c2917c62b1483483430f9e21dc1c2822583de398c19f8c4280af0ac40088225040207ec0fc85bb000e015c187c4610cfe3f840a78c3a80af418410082e30bee30ec02b86ef05460d74621422585622c540088041022e19fc161811705c605845f186ed0dce30a45f184ad20d20d0c3e78877061e30ec3198e63077e0892187c39b061e208c404837d070b2c8c8d98b6e86fb07bc7318453067f103c38c430f89da314c6438c02856300440208da5046e190410081fb03f216ec0038fe1077630ea11bc0410e42118434080bb25ce07ea114cac520d20d043e78f8f18a62b0c4908c4e804b2f8c6d28025095a41a45b68c5315862edc1148c0281db08c42e84025969a0c6411b4011808219d433b9263002203b492e8211000e009415883f30be233741c242b1987641f402b4025a3fe19141618da517c60b7c02d825d19ba009212ecb6d187607bc03d8e631aba0e9c6ac4225877a3572076c0410cea47fc08b80bb8c82369201fc2fd21e900960128ac520d22db41a087d10f361eb45f192f30d8d00965a68b951856006c55040118b9a47fc93186770cea1914020833f05c6083c08b8da5004a00fc0c081891ab602ec09e825d002230ec151841f0be20df407290510ca23f7c1908707061d00469a385f70986131c2f880110d5a122c041403f808219d48ff9263041e045c6d282e30cee0ac427f8d5b01da30ec151803f20f903b627f8645008219d48ff9263041e045c6d28025067e173433b85f70be21944383863d032a00fc1c280ed02220892158c0410cea47fc931820f022e0b8c33b80ba846f2d345ca8c2b17962a845f88d65045308c40d185d0822f00f458a40bb8af2173493186cd23fe19146d28025022e30ec1c882290a123b7c1f680bb0d9e07bc5f142298b361bcc1d585ef002224fa08bc5cd24c617dc28885f1046e1bcc3288011092a1c1c2ff4041808204fc08b422783d20896190830e813f027c980413f81ae440208bc0410052395c23981d5212e04fc58a80ef056a15dc19e81a90e06045c6aa81fb03f246642de800903d20c3c190905107320fcc61d83ab1ae613147458f9f0a25087e3338675204d04fe02090971cae0ad423982b10dbe0b8c0c786dd0d7a04fc7e983f718760eac1008740842f087c11282171e59087e781821f1dc1087620b821d043e08a46b6421d9e5a08746d342238806089c11182251b4d089e6bc82271e81100e7748f030452357a02fcd550d2649743a887528083017c020906101ba038406987270e7619ac31b862f22d6208461d8e8b041e2c542b483910806112c2d786708e77017c020906101ba35aa38cc3190e3109067048ee104823c2238cc1ef18522edc1f49277254d1b9e90f863383de2db21dbce5b1be60904735405f8082418406e80e101a61c241db805b05c61b048b586530cd60a4400087190dce1d3c3a5925d055a4c9c225805f08421ba41fb874d16a9017e83186851c96017c75043b78082418406e80e105be18ca1d8c231049a) (ReplayFast.packedGroup 6 0x4c94106855b002a0b645b04015802a0a9c4fd420d8b9600ac3eb8805041a183451c420d864e083a089c033064e085c2ad811314060d6c26b80f316d6136426f8b67023e2d62089c033042e005450040f381e6044c10640158a820c9c17091b30cb621ec8e58cf30ede135c2278f8b002a2d5a10bc0331dba0c9c0158a45041f3ac407a854105c2156c1ad901b09ae113c71f8c3c841b03cc0a1808d032900ce019831f118608d4103823500562742019c03303f728040158a4480673b74019823503f6081e4c682a7132507ee6ec802b138900ce019899100662dc4193865b02e500ce2e5803311d62742019c02b0b961f5c402870d064e3ac407d85410f9e21dc07a8033022e3132019c32700661aac683855b187213a481241738a8215748e592bf1c5205cc3a341a58d2e0dda0c8c72317cd05563218584829f1a5c24341178d563fd2076c1f51899038e47583e8819f0ca449a409f83521c0c19e902718b2440404f90968157018c02f40a7866646ea051c4610bed019e230934680af02d408380ae80ab11749844041a0c210a2012ce6323fe24ea00ac0f51c7d004609a92bd1fd9000e5f18c2916da41a400a800318a62c540128bb6800b07740514003a0d2015400a801108ba36940f78bb71296314c067806700ae273c02080031486196c00240038672000a002c231064e07bc16881a103e21ebc07c85450682069412887cf0fa21e7c3d681b1261609e405580a7040e177c34c885f00090106008845d0d3a398c92485d50cb60104784406798a62edc118832703de0b446018067049a17443d58275034203d47398a42819f314c5db8231064e07bc16890690022117432286670ce647fc11d87990f3e019c92485d50cb64c2c78282211ac1019e6298bb723e6300c12682a0800702f403b86831ce646c465b804903ae000c0ec40579f3e490c06991b080ab00545b68c53176e006c561401597c62c5461487270022117402b8bb720d22db40f782d1002a0fa43e8879b254e02948d886e100a9017e2128fff06f209fa02ac01108ba1a7477682e3046619ac32f91cd007a024c1ca819100a9015e1689069002a004432286670cea193c32680cf170e0d0c3e8879b16da1cdc5db4037849e45aa00acb150e42004422e80150c8a1a7401b82c31d160b448108b4d172a4b74370916b03de2a848d8866b0baa034c30540379852004422e80150c8a1a745b681ef006e425c09f8e5700520ad41cc8d550dbe0fdc02ac73f187500de5db832716da07bc83480150c8a1c843848ac300aa40846278037126a273a01bc01108ba2db40f790210baa1a7422e86e122d60b7c01b405580222edc1938b6d20d210148f98c030e4a09340d18231110a214406482430f421eb497a82770e02177c32440378cd646c4069805e802b004422e803705863a2c13e82d122d626cc5a6866b0cce07bc34e8014806f30a45b68bb720d200da020c66b00a900de0f7823104761e6c3464015842e088c2d4861680232c5400885ed0cfa2f8c5b68c430c6e07bc39c8c3a8023004400a8b6c804b0b444758264802b2f8c020831918520b441328bb70f9e21dc8d98c5280232f8c0a7804118862f8c5b683190e420094008820123fe41840fd919d03f244dc8ca85bb0b7a1bd4003821d18a62edc11880ed0d8a19847e986811ae6118461d4011804a01045f18b6d063207bc390801119e200543228c53176e0cd411885d1180600dc06b80e302a900de6aa811724ba11843a98681230e1a4a00ac02500822db45f181ef1dd2199c33b92631dd6005401b805b00ae3eda01bc0110082490c06b8036804b01046218be316da0c643908011004a08048ff906103f646740fc9199226e46542dd85bd000e019c6298bb7046203b416f805b0cc21a0432d846118763f8403d8d931b520e846c340ed976e0cd460191f30ba231fc2088cfe80cf310c5b680670e420b7c02d86610d02118461d8fe100f636446d383a11b09019e17191f31bba38e478f8f33015a1204521921b189500965b681ef18a630a45db802505be019c02d84610cde038c61d865b00f63582012cbb70462314c19a831903de300c01285d1055e473467d870b19f1019e0338b6d03de03b406b8155a49241fa076c1ef0e42398c340865301da0b7c02d805518520ce40f78e630632310c206840f18a62edc95383350f3207c43cf8a432616416410180c305d618b40e9814b0161015602a925d230e3bec2198e0881db47346148025863207bc88f91f319da0094629406796da07bc3229263002a0b7c02d8c2900af015c19583271771015e18c8bb7046208ec3cd87d1078d005618c81ef041e00545ca8c2b17e24a74118820519da174200ac31903de447c8f98cef19da0054012cbb701da300a00ac31917720ec46024011962a00542f6801117c62db40f7814f1cb9005658a8057002a2cc41688b4c802b015c0128041029e2de4544801517c9015e02b9137004a00440208be318522b1483483430f9e21dc1068e5c80af015c58a8c2905a22f8a02bc025002201045f18b1518522b1483483430f9e21dc10680570cfe05548ca8eec80af0044020802517c62c546148ac520d20d0c3e78877041a019c10081fb03f246648ca85bb044a2c540aa800700ae016c10c8c3b00f635d46bb83b31ae108661fc86d709fa086202bcea30bee))) (q (q (ReplayFast.packedGroup 6 0x32640f58587172e21043a48329256e2c92116c4e5175d0796393902103c9083e22784b483d714f45d740a1862a14f482f4015814200545cb415b85de4902085c33905be186a078c07703ba042c0e9926f01c902860508015179903b61c48f5c814303b408280a081b305fc8818d24814303b400a9097024e4404061833d0aee496c050898b031e01f496e8c650e4e26c435489a50532056c3298c5901b203c4357897f0c7e1e8c3d387430ffa316c2c989af135a153c1bc84a28143063c107817b067a15dc92d90970af601f496e8c6508ba16fc2dd85bd0c6a193c10a8299220603640ea813f084a017c05085f906b2144c6ad89ed03d62bda076c01501da08b4616423b8126144431b934703360e6437d422d845a03cc9238219048208ec7aa865b066a1bfc2a081a1183e1a1c5f9936b08ce13642c782310d624aec43d887d10fe1d5c3a187a518b612dc14d8439049108ee120822d01e6491c10c8f5517e646cc43f87a510fa1d0c32d86b104762d2431f8af6847715040d0846709b208ec2f5424181e63092116c2190132288404c80f3145628bc32d92bb10fe1e9404c822c847710b425b4237a162205a08fc4d909be302a076c015023e08dc4db8fdd046e03b44db423784d201c4516422d93f218fc4f641e18a7a326460f411f802a08b4344855b0e4215042bd826908ba1a1c9b58c2d066a196c08f844f181e18dc11b8c1f01f64a4c3b6877110ee1e7c40887130d5e08ec61281e117e618fc6d2423b8d8648845f986970475047e39085410482047c61242418e4215042708585106a20dc43b876f0e264aec4a486af17e6307c19c82dd1ff61aac37a91511a0108ee16e86f4846f1aac0fa850506de0e0c379411f823e443460f411f8aea06a408f870707fe350a119c3fd249e12a421f422d802a26d42a08167185a0cd432d91cb09ca13842748c1f181e07d4612421f92922dc2027c4e109b2272200ac04f002a2dea09bce7301b2012410f8f8c809f0054027813721c2085488080c3064e08a41168721204e194c5eb8b330ab611341b5422d845a425c88080cb00fe0234061807d18ca1c9c31a86530b26201c3a4906b15ca0f2c81c422f943a137c50b422d845243845df872715be41ac16585028453079c112c727035f0c8404f419f88c208a209bc015032204da0c2c0f501ae065209bc015026d05ce06680cb22be01940cf82aa826f2f9c0158b32809f0054027811397ae02044d1404f8226005409b857b08ba0cf4632807d0e4e4b740b9865f0cba16fc31a864f18b2425c1cc81d5027e0b8c050804f0a261bf20b9c45d00fa18d4353864f06f21a742fd4137831e044e00a8191022600545f3855d005646cc4408883100a1d244c48e27165a287c03b906b24aa2ca2089c015032200545f38317064e196c0b989a2802b00540898185035e026409b82190a2a04141128a0f141628145068a130ab2136439186b8844b088c5d98bbb04321454112876f0ba62ea2112c87b106e321c9c68b82835f06140d78225041e05ec4ad422584d2267a0d7c1af02f6267a0c2c0f3001d044e00a818501e6089408282e100e2283c5098723022621f43a1821900e22814358855b08ba3d5450684d908ce46a425b8a09070e08a6049851e844b0894082c33d0aee0412112c0f304324dd418b8f5504464d6c1164185802a06140388a10830b005411282290e4e0612114c2230452224c420874904462eec3348b24845b40644494229933e13845d94225831e005411181e1002a08a41128892845710bc7144225844a03d44cf84e5022e2eba114d375062e4062112d3751d61088e3918bba843b32544c742198672094c16d861a82d300ac500401582d20052107c4eb051507a64e18dd9132105a62bb833d020a05a4007832725ba0a2c0bd899112c6132464989c282d305a4390818588ba409c32f865d18b20cf42bd92dd00fa063c84882150c6a193c0bf81d5027e109402f80a10bf24cac2898d5b160a113c77f41698aee0cf40c28105a202425c92d80cb020a01fc03e82e102d106161078167001e156c19392dd0516258c00792dd05163b740b38527204a406c224932b25ba01f43938c59001e05fc2de833d0e0606a484b8fbd053207a40c284d706b5061635484bf058609ec1a284a10fae0dd440281850b122b2c10bc44d1371083e193857b08ba4b7403e818f0e4e08542df85bb0b7a18d4354864f051631640bf81d5027e0284212805f0a26325c37e8acb007a0b0c58089ef1c562602106c315254d054611a89d0823f15d435584f308f211ac0fa834f0de605447f484ca8227330c7ba86a081db15744b1814d063e3264461931326561adc4e14015802a1c8c343865501da03cc6288f55189a044c2ac931309b231142268585106e1dbc64a80991489044e2bd80f318a20b8422e81130a2230f422783891d3a125c87385331b49044e2bd81130e4211741708eab089e30f46d280931c7e18dc951828720c903ce27f80f28227135c0798c5109b2137c626811f187903b639189d1046a03b40388a4481db1c8c4e8857b064e00cc62692950ede1f441a940338ab61504391857b13a208d401986ab02ba12c43e887d70ede20147c5858501ea113c6838c3c806713a427084e5187a03b462840158066005404ccfab241202e40598098802b00cc1938edd0226) (ReplayFast.packedGroup 6 0x3d4535817903671da42584177954606cc0bb405f9ffe0ffc29a91b10d5601d438b82570cbe017a0d9c23519321384199848f18be1dec3b78b4f145a0c740d980f50d56341c0c98c0e82ef2a8c19981e102ee307c62f877d0ece1dec4078091145a1abc998872101f607ea0bbcaa3046a05dc0f0420f81221abc0fdc4a70af61aec91082c30d2e1bd437b86370a2505de18f872126620ccc62f877d0e861d9c3bd880f025a138460f84670122247c357912901ea1aec242922102ee0b0c1d186970dea18dc60741e183c20c9c0fd869b18be3e3c3e78d050af907ee1078c9904f207ea107c22d03f71c444208749262a0786551869b03c2123a0e3c17b1381064e2af901d089e1de208bcc4d043e2912019c19f002a00cc08b8c2503f62afc0e38edd16d2064c51f87210e463254628876f053e1f44589849f1801071e5b4820f05c204ec1938231062a300411f855f0a7e032422681c724e908fe63084d7198e4da2107c081139507ee01981171881064e6ec8a3e8267059c4e041178066067c00a800f09fe09f40c9811703f61c8c0b68133148a0a9434341fb822e064c29f825d001e13fc13f41178326003c27f827d03f605b4099811683f7064c0ff8aa28327003c27f827d182e1a440c9800f09fe09f41b241f5802e28e20c9c00f09fe09f455b85e7182d05560708e92822f0bb480e9043069500ce0cf857b02aa157c019845d184a045c390872318a240743bd8f8f0ede1f3c41a8193147e3e2c07a81f506a21aac7aa8d07139630dc227862883eb3e2c07a808b188e4a544e582e1016e30dc9b4823e832744b44e581e516d212ec6004117984a40747c787cf0e6102de31b851101264d1c37d83990331022e29e8c46806705540cf808b03ea02dc3918721022e29145b881fb07b600ca08bc27d09e6064a05bc1f50e42123c05b8a2d203a1a1c9b5877b04621dbc0d980f5022e307c949901d0efe1e943c080c90666068c4da8c2d1d461bfc397865b17e60be414e8248816f09f427980b6840708c48fb41f5a55607d40fdc7230d4a1c84199855f03261a1c62682310192407429e8ed50efe3e3c32987a5106a090c101820f0b0a138c61e863708aa07ea107c449089e30f431b81fb8b2e018c34041938666176413e8193104213f43298ed513222d5c5b28b41089e14f418541f5a5561c8405b86870383006c61640b7a6620ccc2ec827d0326208427e86531daa262c5a48b45166e113c185408b811605540cf80b709ae09f400b826b16e102de05b808b02aa067c0fa83db038107d605b808b02aa067c00a81f5041e10742a081fa83eb02dc0458155033e0706794841c816f4aac0458155033e02dc09981c103ea1074272801713a107d629e81c1802e313205bd2ab0abe1c9c13e882109ae13f4329841d0a3214f4633844f1865022e0cf8155011602dc27f827d002e30b205bc0b7051607040fa827509d20a6a0e0c48f0666093c13b40b7891e0a1a045c19f05124aac998913b0aa60c7c13b828d04aa0b8427f810f0dca070427180b707b20664045829b802e3042146c289255609dc998828b09ca1b92145c017136d0a269559331050f09f426b86e484ef005c6104275891e1b920aac19f002a09d455f872102da408435281930d7e058c410827d041e194c32e84d709fa08b42d980430c6a1bd4161815514d6295c54a863f1a0612c20aac55b151e2a645258a5f089e055431f4275802a2afc00a819f04ea1aac25781f525560f6c5518277262a23ac3094275802a067c551827509ae09fe13e93150f9e21dc8d98ac684eb2a8c0388327045a156c13a427d8d4a1c9c35f8163104219742d980430c6a1bca13dd0b9149909e62a089e284ef0c9c4f1855b06b509d6812835b0c9509962a0853d13bd0976064841484a314f420e424f89ca1302116c53d1575083e2b986bf1b7607d423584f3022e12cc2658fdb1fd23d620fbc1350969067e02c8b7a8277094c18f810f241204ec144416589b2093a080c4d920bd01660b28f5502ca0b8400a8059045a29ec5cb8baf065207dc39082230202064c5d9819f1712178c8258127041e2e820cfcd0f026a1df425a8743123e0e1c227819f1741090631b806683270b840b18193104219742d941f7802a059402c8a7b172e0ca476e8a11175e157c0d1822d03ee2eec37f82411d462ecc9ad824f88ce48cc21d91ca84830ca42af8b89052e162406291aa83ef0ca42af816505c21c9c080835a832713fc49b405982ca00548968a7b172e07ac5d4832902662ecc9ad8059044614945c481350c8d01660b2813326b62ecc00a8a7b172e0ca40f5810f063e0b8402c8bbb23aa35a45c4812704a60a22099c4ff051901660f5801514f6059417087270202064c02c8bb282032ebc26b84e326b62e8435f88d0818b157c0fb4059865223f42af81a302ca05842c392331ad220d441b812700b204cc09a88150ede2e2412982db06760aec062824108ce2ebc6308a111f164cec017810084831abc25b8433087a10e41c487c51742118469187151a41064e194855f04aa043c630920903d602cc05c80b1164a0f64043831503260b0c77a422d8a8214f4506416596f600540b2899f045a088c5cb422d94f62e5c2bd81e5171238b47c787cf059a0ca46418b2482cb267c00a822d14f62e5c0b28a10845b32641168a7b0abe)) (q (ReplayFast.packedGroup 6 0x438400a807317660cf42bb925b212e04e488082ab03b60c446128c0104570b14393850280e708ac26c8559015e077c84b813922020aac0468e8f00e6005429e81e7024e030c87082bb04721124227851f185d08e629e858310822d7c60b8bfb0e920a6a115c559015e077c84b91010a7a079c09380c305762ea20efc1df183e077c057811d184a077c057819b0ab6079c26c82390456136429e855b03ce30b46438881100a09142c14239815e066c5c481df015e079c5cc86b5171d077e05781df023a311c0cd82550029077e05780150626066c08e81df04722dac5908b3d23660b1471e42398336156c0f384d9047214f45b885b5089a2d7a11ccb27163a1ad458c41df815e066c00a811d03be08e460082c507d223ac6284239823a2eca0efc19b002a156c0f384d903be08e4115c53d17f61134115423989b214f418982c5056a0fa462291e30fad08ae2da8c0683bf066c00a8b8906260ad45dd419b9f3e0bac19c82df0a52186c17e825904710616195855d0dfe0c5c0d0853d1d620d1c23b87cf0f9221dc1154169864e0cac50940af815e05a47478c47030a05a40578c1f212e049c88080c3002a4384157819b0ab2077c5ad83cf1675077e2e58dd90f9e2fe40ef8b0683372c7c5c1819b1745061651d8169815e005474790e102d24b3c3b787d1106e182416d82af0c1a30520b4c0af1d1e28fc29e80af033208a415e410b86720ab2057c185054605a414b80af17220a745a440af9f3e155c00a831b0342042c58f80af0c322e8a085d24301863e7c2ab810b0cb64afc1688ace82171bfc2e587cf0fa21e7c16f8606815f0b7c22e810b1f3e14c4294814105d60adc057808d2112108a14bc1851f3e155c151854102d206645d88c21064e4d441ad8eb1089e135c07a842b05be38fa0c2c1690546068400a82a7030a308414b8b90830b48f41918143030a49020cac55d247a0c8c18281432482150465584a501ea135c90682ef032906162ad835b1d62135c0c242a7802a068417b8c2117220a9c5a442f7834209546248bfd16c60c045d6425584aa0bb459d802b17050bb6643877507c909565d88b670b961f3c43b8254854705a45068a3d13fa00ac514419b864a0b14648416982d20054967876f106e1f443b68877063614f4176924903362e5c5a782a31859066e91e832302864904924801507ca0d1436982c30aba47a463c86af09ae31a40cd82ef811a0aaa176c015259e1dbc41b86090fa20c6c29e855b0b0e135c2718c2506aa0d1416d82c305a205040cd809316050b6e1f28b850b962cf20b4ca2d148a05a450842bd8ab6425c0939101018628dc15dc4d9089a0ff42c188351f9e205422191db18b50ad6162857e85631134505415b93f6056c4ff42af833208a2156c1410336186c0468259056d0a5e14b8e10854706841518014854f306c2e78bec854746cc43d82a18c462fca14ec23105ed0a6e16283e8852f2d243118bec82170964085428d84be005211fc2e10a71066611f819904be005402f9323225a09e2145c83710821dbc3a485cb228508fe11f819904be017c019801500b20a2c7aa9354851715642c388410e92172c551423f8332097c00a8a6a8333017c0cc91af04be017c0cc82e10066129c11f828a84bb30b48ea8bf28333017c0cc8f551e51066612f805f0066097414584d903323d5451d419984be00cc02c805f05c215642538f5509ae0ccc9ac93690b963ac404987cf01ea3e3c917819884bb097c02c805f00663d5412e86e484ff09fc5f6428b84be1b9402c42898b9649dc1064287984a04d45f9427f865e475409a8e9f184104ee16d813a84fb14f45b240c58abe150414b85890652031213ac6eb169502de23080b684bb13645b24257826a17ca12acbff190e3132128c34b1831087e29e860908ce434a027c04f07a9087610f8c1e838f003c0e3821d12c1093e22b902280bf097c02f4249981e1c8c61e4243948a1c8c516421f8e4631320f4cfdd13a10796236806283c3150429f895e82ef0dbc22b83ee81b313f41b940979c363d9c2198f7680e701cc06c4085886a10cc7c286151ecd01d604b81b880bf00cc0cf801500be01d4042872312ea27444c8857b03ca26a46878f8f0f9e1324258408580ea017c019819f02ee02140f081e883f70c9c758896483d31aac4e891d5135232344b18541062e417c20384df1f1626ec07a8d0703d1078600a803300be05dc2bd81e50e4e129c0ac8e5113510216253932b010905de02f8117802a25d2042c251138d01d64da805f802a067c01981e102ee045c2bd8c990e460c9c39081fb18be3e3c3e7805f0d0e0574258405f8066067c1938c5f1f1e1f3c3bd876f025a08d476e86ab08ea138425380150af607940ac82431c9239342a08f8b267616ac2f080f5014a216442d84490f7e021442583790912017c32680750002095c34280630bfa18bc3598e4b093e18920fdc1170af61384253816d14d607940ac8a95025e0b3472484b10a0a1f4c5568767267a295a08bc723064e15ec0fd8c5f0ef63e3c3b787cf043e045c0f28243252a2ffc25d8b648487280425d8a22843f0c9c0fd8723046a1c84270912b01ea378c166857b043e14f4107421f989a07945ff420f98be1df43b3877b101e083a0fdc23509c215ec0b68abb03ca2a5409782cd03f622ac4f141fba256) (ReplayFast.packedGroup 6 0x3e3c43b88a5203a0a3c5d541498082052404bc0970c1906160cc819f165600ac5ec414994ea298c0158ab681a307d450540c5889e2a9a042c039033203142d8804d010a11740a481850abe066424680db03620794117826b16a6034459c422f886e2e742f941e58a82137c1198bb2830b067c0cc826b166505260cc8a310a12123406d87270292061426f835109be08cc50741859eee0614227933e830b0ca42af85871dea20d41628f8f203a28120a4c19f045e032470d408588ba0134042409790821d2439a4085808214242468727010a2ab426f8abe810b386c7bb8097010a0e42062c039030a07940268263002e067c0628265176605245c442659742137c0d842638a822eec119826b16b107960c28a45002e284208ac45d01260dbc28381151d6203d401a81e51fa90616020822b0ab600e40c283170a820684023804d04722b1c12c81492036113c5398a6106022a4212cca790056299a11cc55b04720964539802b14c109662a084df122e29ea11cca7d155e137c06f422b8332296c0cf802b1519080e227918a81db113c07640a18a82133201ec5410a7e277201cc0a108fa095c115803916922e44199803d183609dc80e80c90efe1e9457b82031daa098c5f6423386660324227841a807b066426f8c0b0c6e024c051806704022bdc92e8d55007a0b7c393827e8073028412b803903322f34967876d1f1e40745cb40398456136427180a104ae066450a89f9144a28ac31b809308c2147c051838d071e08044f681ef140e3a8c10880c900722882115c0a104ae157c23e8587106a3e3c11c80a104ae157c23e8587106e1dbc41a8f8f04664b3c11542338abe11f4119425780822a8a0cad25d1ab5050e7c7887705064b1a050c0a10286065412b826504b22d92144c4cd033d09960cc8b3284af06541328256818b0c5c1f280c50f9d099612c826b175d09661948ec084af09ac0cf41b18652157c1ad4195833206540d889f713f60c4c306884113ce1d241b64255858a095a0d8c26b0361076e144840f0bb906c62af81b1032a28d40ed82b10b11076e42087491c0227a20d8c1950332286430688410e92172c0cf4195833206544fb831303621f3c92f82d113cd06c67c7901d13e906560ca853d036106560ca81b183621f3c2e58a0c83633e3c80e8a0c832b0ca499783290abe06642c681cd203a049c0ca85870b121824271843525ee21dc9058a13141e282438187270d7e15cc049863701ee4874379923508320c242ff419586520dfa0a1c041028606c40ed819504aa18345314255832a09543068ab084ab4b3c3b787d10c1a172c53a41db8082066452d8255150506c60a1804113ba06644ec82590c19050e0508143008209940ad831303b6278c0d08195053629942ad8589089e2aa453b85cb0fa206c405285e485374b3c26c876f0fa20f9498a829794f2176453741db8286056c02081850216076c532826f805629da0edc32b1d81061602089d513ca00ac4eb415b808209940cc8a8514b6276426c84e3062a2a1c54080930c6e03dc1008a4902b62a3439385a90079056e0c28eac82870104132814303b6056a119c587106a3e3c119425986ae275212acdd9033d028626b80410332028423e855b0b0e20d441b8f8f0ede1244122c22b04664b3c11cd01d172108ce80e8a06845740740cf40a189ae02842af832906b608ac41a8f8f203a2842115c55f09ae3ca42c341df86760b02050c0a109ae0104132815b09ae076e6758195906e21043b78749259e3804528415b84ca156c2c388410e92126a050c4d702b6157c194835b09ae02840adc4d7028701040cc89d90ab6037c0cf41419f1e21dc147410b957a4b3c3b787d10d9502860cc8a1b014227da083c1ef0049038e2dc8bea80e71424088855120da12743538f3c8083010403981f30332089206fc32706b5019692080cd019601940a184f502ea076a020c0730a12015c06f8b410082037c071810700e6142402b8bf300e6142402b832b00564c345c0410780e614240f980571445038e06f80730a12015c60340df8082037c08380e3169e042c00a82c5032a2da2085c07303e6056c08540e38082037c083855d002a0cc4039850901c606840a08b970c4621ec38786af259630920a0c1a106620b140ca830119222e92071c07303e628b4083801500e60b14071810b83e62842083cb71185a01cc083801500820c941628c911889037e020807303e6037c0858c8710f621fc3a28141140215042ac8b5f0cb61adc22681738ab208ca0a0c10b190e21ec37f807303e6037c00a824d065a0c6497a82b5034228b2085cb7100e6037c0208107185a3764622410783e6291206fcbbb002a321c441874907ca2e5a02bc2df021501060cc8073008205ca026c5090126037a020c54f1f3e490c17581410a62032c02b81070082008c032808d009905ce0f380730a1200540ef845d02e608ac6168c25015f02bc5f9422ba6ea08ac6288a3f18022da40d0830082e748f4920830502e508ae11582ed00562d02115c559148a2dc460381a10a820b141ad9363069a3ac426f80a523f603d496b40af969e02bc51641df802a079c5dd8b8914222e5c162819505da2eca0edc46b04dd02be0d085ce80e7076c0ef807321c22ebc5b28319015d076e039819917b902be60f822b17fd01ce05781df1d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x137c1fb8216815326b44c5899512ba25fc11881ef02f5028604b899912b61be44c34039805a025c01c80a102e606c40544173812e1f3c43b844d23662712050c0970ab605942c4883710821dbc3a481c7036226b4050817312b906c604b85cb040d00e604b899512b6261c4d081b1007107864e289ad05da269a0b3c02d001e025c4e5802d012e270c84b81272202030c01680970ab6059c15d89c68397072c4e841db812e267a066c5510e06425c03b91010aee0cf47de80cd0b4e0aa48b98c64839726444d489b5062a0ad2099c44d026506c6226899882e7196c2da8173236502de39380b6813b113404e417390f621fc3a28172816f4a8c04980a3093202da0d5c3eb17320cb45fa40c5889a031203fc07f0619065e35f84ff08f62082008c205049a0b1c00840ed89be03b206cc63701b100461978010830b0c6c948417b863a0ee2099c00f026503a619480e882cf171402d4165808a07820a1c1610469042e0b0805e8067097c019405984be0162080c16104d1025e0b0816681031014040404582c205ea00cc1ab003100f651d84d9147d00b604b8b4f012e00f4016810b008a307c08584ff0202025c0cc8bcd0286303c22884e3088d042e0168097008206640b28aa3179a309460f811102b6414412e906102162bf20b2c475020214fc04b804103322a8c5e68c2526b2182441a8f8f1a1e2fcc16f816506be0d8460781758126028e31b80a282cb182441b880f08ce066410f848504e209cc2d641438126118431b80a3040211349bf8afc80cf024c31b80670a220652080c097007a305a04bc097007a2d7c306819920d204041949018823745ac32984d48203010453580978202025c29f83151a69025e0808041012d03562ae80d48203040401e802d008a00f40cc804102022ad408d857303461c9c3708164823700f40208ab52626046c6224045822213d46599051008a02cc20583d902e904561938a7a8203050c08a81850286045401681010a7e0c542af815b032e09542668b88832f14fc1444115828600b408a8101007a06640d1815b0e4e05966748bd717520d345fd414380822afc02081150202050c28487271d7a137c226860f1559050e01e8041156904060a181650202061629f84cd1765040629f81010a7e13345d74165828600f4620803d262630fc080c3150201052624b83f2828700f40208ab5157e00f402083df089a15642c488410e921cca08ac115005a06640ad81490346050c6288be118020c045d9414382920104016815b158200f40cc81430a7e05941f14143862a06148ea8143171106165f38255180d05968ea8bfa829300b4020819902c904560208ac1007a06640a4811518824c4c18a8be117661b540ed81ef162504569898115030a065c5d78143862a172c0a1905e832f1bfc0d185910c11061618a8101189904566228115187d050e0a187ce8293010401e814882cb056c18a8ac7157e2a2c15a8a9482b70b7c0cb414987be2b0455a8ac7157e2aec26c86b714f5050604984610c6e019c86480e48253343c5f9411b86520c5495b86d502821f3a08ac6ff0652157c0d1853d02c903561958ef4807b00f45a7803d0082066402a8aa3179a2e5c57e801703de03546164047a5ea09345f9403d805a230c17f83111ce6040c05f80bd18ea00f42af8329023609f408a80c3008d046e194855f11860bfc7398103017e02f422e8085018604a208ac0850892406a01ec04114d6010401688c305fe39cc08180bf017a066422e808500aa030c01e8a8b14ae042e0f780d58e4e39c201ec55b00790216863854701c900f656381e314f500b6020803d01aa00b40c28084805b045401e80d50a82052408a803d0ab6035401680c303322f340858c1e822b00f412b410ba59e1db45cb8f8f227903a619b83331731037e7bc8f4f082237a206ac03d1459011e86281cc807b03a401680c3007a157c19481cd1f1e1f3c19480d4807b037c02080e9007a29ec6ec8ab4807b03a401e804701bf01045354047808e150402080df0ab6036c0268aad02161f5c402811a82170f942e58a6e81bf06c43e8883707ca172c14b860914ed011e0cf8327062e150402081990ab6037c80d84d7089e056c08a8a80807b03a40208047021629b40208a590332296c2a091b3007a21ec530876f022a07b2085c0410ab603a411580470a8215ec0e587d10fae1dbc4028f8b259e162407a810b0a9e045411c8ac704b209ec7518f9303de2a5434b83dc821709bc08541cb808238042e58a4683631dbc9678aba81d300b406180e90abe0ca40e68f8f0f9e1992094d32f039903a602089e281a31db43b7814126b900e62a080e8805b03440168129007206162a08c17099a2e5a01cc1290a8203440168039029301345cb8233181d04a60168a2c81a301040168aa28143094430e8c18810b297c37c8a9a807b0cd430f402d810a00f4068802d0142175a016cba9062e00b2068c03d010a034429f84cd142103464fd826b141500f60688085007201040a4803d008206640948dd914b61834420874907ca036c52e41298df2296201ec041010a034401c8a7514c60a2c0208a6314ea172c3e7879f046204a401e855b0b12072c527820501b62a4a0a4c9d513ba275c145860c81a301040238085264a052406884cd0c1a0dfc59240d181a206145858e010f9e) (ReplayFast.packedGroup 6 0x2ae4cf8ed51321026e253932b00be156404d83290172317c0968f8f0f9e02ac5e1819f09762cca055c2d318e203f45d784b116c9026e253932b00be25d453d8abb152a2a2c535812f07a20b340d940838022008c09b845d0aa602f425387210af602ac01280230e42004409b845d017a020c04d40b9935201844d1409b80be129c2bd8513010a026c07680b397ee01845e7409b81da2ab2012c02308ba02f40548011004600940349331026e026c55140698c6e117405e837106de1414811817700d20fd4876409b894e15ec1ac863700be156439088c31ce60bec07a805505c6483c04d8537066625fc1078af6804b0044011813708ba154c05e84a70e4215ec01280aba2d61b843608fbb012e14c48d885130846198c03191d90de61a3c003845f0422077a012c02308ba02f439080250107020c461409b833e2df4368899481070bf417d82ff00e6456c041900f015502161c891b50b8e16ec1f34025894e15ec008851306b2008c09b815900be117439088c31ce60bec09180731fa603c407690f91c910046011813708ba02f42ac84a70e4231d405f912d118639cc17e82fb05fe040c04280c3004a01cc0a090c90022026c19481cd0efe1e941018bf7160a2d5c0988ba08137080c5564011a6620042039c6bd2535004608f801100e5009616f916b0d8248da008c025089e2e345f48af300222f1a012c02501362cdc051cae903de2ef204dc32f03ed01ce53f8a991496297c227810680a714fc15c40238046017c029814312ea01cc03ec113133e270c31c916b00c226a2039c023028626d2029c02300be129c03e92dd212e18d410a829905c607e40a185371305008e390809b01de008c049823f08c2144431b80a3268e249c85a82010c82295c572806115e1008e077872100a606f4284815b0222486c630807305f602cc05c90610a5e11bc38d920f00461c740438653033a1b743208a5715b618c45854053813a03bc2ac84a726264da4017c585106a20dc41d8f8f1f9e20543fc880f0fea00bc687901d17422ea408d8b88805f29ec55d8ab5118e2ab4233836107920ff426a8389097212dc2098483090a0f1401784410cae196407380530bbe1a1406383ac81df1564253872118ca15dc19e909718b207cc88086530cbe496c09381390d5e4c4c06180b102824da404e82e48137129c390809b18ca15dc19e909718b207cc88086530cbe496c09381390d5e030c058814106c61564077881b0e8a164c2228389181103be08f8559097a316c1c48c0a81372a8c25387210136024c11f8461048208ec31b80a3070e125c16f82010c822bd456a8ae9089a0ff406481350391026e1b19083025203bc630809a825315640ad916b023e194c2c288351f1e3f3c80e8b8f09aa2e3204dc3630e06069c25380ef0aa206f42848111243601cc17d80b90a5e14d4237871d0e36483c0fc80b10cbe1974357809b236a021c0418635201a190421082c315ba2ba457c826723a103be8418559023e03bc93a4125824a247a085c523087d03c6253857b0a260d644ba89a5135604d4635407380e6486a077cf8f0251035660b9083185a119c1fe85590dfe1f14400881708ce136426a83890e164c3a01ac035008e03540858a8b179a4d7c7c787cf033e172c59940d5808e0052066c2d301a901de46182fb1ce602f40784047806a00e422e8077019a02f409b80ef172e2a8c5a783330d36068c80e851b26621dec04b804681df13842ac82d30626165453d8a6b064e3bd428d851d045a0d3404b8a94819b00d40668fd713c6165451640cd806a138403b8fd70ab228b427b82d314220c9c77a92dd0a361474511834d140101de01a8077019a01dc0778b97002e2a8a077c03500ee156416983130b2a4afc32d8a7a80ef00e407780bd006a138422e85591ce6230c07a831100ee30b45dd82d3064e3bd4647853d00f231340ee80e480ef03bc01c803509c211741b38117172e2fcc19a865b00ee4cc48e541178072230c1888e7301ea02f416980d50656323c03c80e503ba07ac015827c81df00d47eb8a2d006a3f5c2ac82d30626291495f865b142103366168595158d00d601a802d00be268a01ac02d006a26d204bc72722d61b843608fbb0cba46c4041911500c500d601a802d12ea267c1358990809f3ef40778226806b00e422e8035026e025a01ac02d00be0894016805f0ab2129c01c80cd00aa045c09989b712ca26140fd832706b607bc07a84d709be013c73889bd0cea00d2099c0cd005a017c01c8055022e00ac4bf81ef1ce219b432d8e6a822f156401c802d134226544ad897906560d6c75881ef05a2116426f80f51ce239744cd89970dc6341a066c02d132102a68b586e10cce46c204bc0390ab200b473980bd13a226444cf81cb03c601dc0618cb704da0afa01cc02d012e00e44e140a181924c6201cc039005a07fc0ed4039805a00e404b8969007200b404b800f12e625c429f805f12d625b418983270ab20b6201cc02d012e26d40168097022e00e400780a1133227044c685cb0fae201430489bf019a01dc0f040a180720284016800f019a059a050c53f089a00b404b811706263ab40a84039805a025c01c896d12d200b404b895912e237644b34039805a025c08b80a9062600e4239813f1cae00a40b2800f012e156c050817f064e406c812813309ae)) (q (ReplayFast.packedGroup 6 0x20dc6168bf3090a161463d82df0186369402a92a303de092483f83b51a81018600f801104861c8460b806105c201a410e8063192a1a1a034c2e11f71018e3b788370ee2204400f8011048615042ac872109b2119c2c2844908a2092431b8093254606942fb4061979a015e00f8011048615042bd85590d0e32543b7883700ae160426f824908c218dc04985f70402021473140578af616142248451049218dc04985f70402019c6d2402f803e00bc14680538af62f343438da500aa00fc0f7844f049216042888e64807f11746d2805526fd00be1468bcd005e007c2848057179a004461680af172d00be00f8c170022090c2ac821d08ce1a1c0d091a3185a1ddc37f8c56803f007c008802f00be00fc194805308ba16c4030935f0ef63e3c3b787cf00c615049c19293036a067c5998bdd014a12c404b82cd1785018e1e38a1e80c302e495080aa80a7007c0178011007e017c022807c807f017c2478a2d136a2f347d98b96807b1dbc346402f805e007c008872100be009401e85410642027c4ba826114f500f60d789e2806304bc0754025802a2a2a011c17f18b1007e011845d00221c84018801f05be0cec06d916b0dc21b047dd865d0a5e14a4298821b004a051405a842700c608441d24025a2b2096c35680630bea162a00fc01f06523b742ac803d0efa3e3c3a187cf004a024c288804d048203dc1c38c97007e019c5788b0f026a247a01fc4a709b24d6c5ff849f161d00962ac8329007a1df43a18025007e150499f8a23026a018201fc0250ab20ca401e8f8f106a1df43a1877f0f4a1614194844f01662e845fb8b571eaa032409a8c3320b210c448f4025894e137c9b48f550165007e76e801f094e09e44f1803f0126144402680f726ae009452b403f94f611742ac8aad09be113c2c2883710821dbc3a4933b014a02a454a849f14ad00c601187210022123c01780310c6e024c288804d048203dc4938387216a325c03480670b0200fc029406995d22bdc09a81251a1d014e2ac858509b2190457b40318ab200c406d916b023e194c247803f0b0a113c5c68ed5168900fe41a88371f1e1dbc12240318062113c5c68b4517d24074064877f0f4a04c45794031891e303c2ac84df032616148278b7c805f1c84008801f1545009664b8066804700bc7aa80db004600442d88031065200449928559004a02dc1618d11007b343c0e680c91711009619480b309be0092018c011004600bc06d80311eaa14249928559007a118431b809304820fe41c38201007e16047318053013201a45a38bc903de2bd204cc4a71a1e028c13a40698ef61dfc3b78745192a12ac0648b1a80a727e450a81ef13d900fe2c28067089a2bd201ed3250ab20d8c2c284df181d00c641a88371f1e1dbc68780e2805f008c008802f0c6e024c288846107f245d42ac84a70062136401e935b16ca0a9461f403180ce2c2c0298ada805f070c9928559094e4da404e802e804b156404e8585096a20d409a8f8f203a2e22011c7210022007c01280f500460b7c06d916b0dc21b047dd80b7018a1974297821b029e2aea011c0110046067c551832713c62ad45358a9519260b2c52b40258e42004400f855900622a2c01282df01b602dc06289e3157613bc55640318e42004400f82e11eaa00c499989e3156a29ac55d8aad015a11441b081551b7d009654580239546278c55a8a6b06922a5200fc01504be06ba008c011094e007c02f8023017a154c22e81e90d0e1384012819120d2088c16984b1019e1f443e9816d101e1d9c03b88c31ce6087417d80f50a7a119c242817906be049c3648422804b007c008802303d21384012800180d218dc1cd805f179a1a1c0f4845d017a15ec4618e73024601546d282d503de398c72e8e651cce36e417186df0dd20a440008e6d0c02418c4808b970cb6397c73587e11f4600fa012c011003e008c0f484e108ba129c124802500ee05b4074812d18be1df43a18060810b07bc6d24083985a0a845cb40618ab2113c1c4851709690096008801f00be008c22e84a70af6144c12484a70e4202140764023803e004408081e8803f00442bd80230e46088c00f81e718ea44b40b6821d00aa369429e84d90326019c61e401f8022008c391801f047e118431b80930a222f9c2fb8241004a020a00fc0230e4600441f18c4504460c9c12484df08a2007c04c813b02da07dc603401f8022008c3918be7003e00960f9815b02da0184603401f8022008c3918c45049208741b0846717ce137c1118559094e15ec34380250712038400f805302d9007e0cd8c07058a02ec05f895102be007a05fd1931e8e062479c40bb83363fc434a801f1b4a464c90081ef040a3b6a012c6870e463114124821d06c22f9c22883e30af6009405291771a12342c1fe8182804700442bd802308ba31d4896821d00aa36945e6868709b207bc0338e630137113c1244023802215ec011823f08c218dc04985110bee4d1c041815b040242d405d40838af608748ba84d9032a3692011c0110492008c64c809901060872011c011182e0924228857b179a008c284921b0d0e369401381ef0aa9008e0088249043a008c041c16d03460352012cda503de398c1009195226e47fc2f680df1e3a08846bf4023982e066c6168b970bb62fca008c023026e117405e8011004a020c03480a90135) (ReplayFast.packedGroup 6 0x843e887d70ede2014929803713c628fc2af85d905d20092018c0270e4e0584018818f0bb220841748032806f00042ca89e2804f009c0008037031e011c4e54037800200b2013c001005a011c393803c801b010c0008039008e04dc22e80bd004e0c4c01b800d012e156c55f868b180100de000801100421f5c4028313006e17642ad80248087000401c8727008e04dc016803d92ea02ac4e58653104100de04582d3062600042ad839f00423bd43e784e51f1e2ae480e8bac804f000401c8027001a063c01b400d8d7e15cc0d3870308d6350c27984cb07fe1004259800d00ba185438f9128806f009c000802d0e4e176441080338ca600da018c001008e3092013c001006a309200cc24f08020062012c0011c4e2aec3458bfe8047113c5d0901d1559006696084f106de07f404483d700b900461948114801f41848cc81ba8003006400087231776006400880330062003c000802700320c9c0f480250485003e0008327003200440198023004e003c0c881e905a60f1c3e787d31f1e1d9c01e901d02d900f62ba80051ce6230c10e80f505f6139472a4001972e00640118687000249240e0816c80032e5c0088033003200c40138001003206ac0f48bf30d0e090c27b824d04620684929876d0f821bfc6164001803206ac0088033004e07a40188bf30d0e0934000816d034638b4041877a8003004401980190046009c00780310d0e0c6411881e90aa602f40d3845d0aea00144ab90ef11860874061830309ca0004616824907e21bfc32d844f07f6091a013c03d0e4600640118ea309fe0044019869f008a009c0cf8a8d15ce2f1401fd0bd093d009e00c803d0e462eec00c8687003200f40118ea3002200cc27f9265007e4dd4391857b180e36941218043040a07bc0d0802719de0d32022d265007e4dd400a8065008715ec6d2824308b2087201fc723002200cc2bd811d02da00c41118c070d0e36940d1834d040a32d201ec019002200cc029801100660064018868706322e5c11880231d4606ac60b803d0486068464a8c2d17e61db437f91a4807b006460b86870032008c08e816d0e420f0c5cb80c903460044019803101061e8440085930cb62fd40988afe8047004400c8022804b15040f84023984a1c8c6284019802200cc39080190046067a00cc0190e42009485785d91042194c32e84d3006e00f4055803f1daa2e243158bae807f2d943158b40807b25d45358a7b152a0b4c25887cf0f3e18fc52b4037954600dc76a899516fa18ac5c8403793162cdc3158b48804b006400889cb010230941698bb318822da425887cf0fa23e3c3b7901d24a62afc09b8a3e803300440198019033e1c84011c02517c20ccc4108653019240743bf87a520b22cca00cc01900461c8401f80370bb22084329865d09a600f40218b8914222c945d7824d058a06140f78ada8087010c80e877b0ede4b3c76a8b6480873b54500403d952a2aec5358a7b13c60b1401e92ce806f00fc0118011006d00fe00c802300221c8461288210cba134c5518a2d172e13ec60f4019804600443908045003202f463a88c305f648740398abf176605040459369032630da00cc0330e0600dc27f85730d7e058c410921d007e106432e82fb2516133c00c81bf24ba11c498180b10086021c1c78635013a190456d8a5709a22c2a01bcabf17662da40268037180101361798b68808b0044390804511860bec90e8c24808b008c00880330e061c8402284ff0ae61afc0b18821243a00fc20c865d05f64a2c2678019037e497423893030162010c043838f0c6a0d8c3208ad51496134457a40458022309201fd21d05f615cc09e8147016206fc0dc852b030202dc0cb4023802200cc39090af04524b7462c90272202008c84b86af0ca6030c065807f024e02341208c01008a156c1b1803e808b1f6c62087b70e8a164a01fcb93182a2d2c118832d255900be23384d506c20744400401f8726464c03781d28023007c017805f002200c60c88bcc802300c400f8011048600bc0f4804509c215ec07c92530ee21d9c01f837100f205f416a8da4807f156400f8011048600bc0f484e10136244a018c01f0af6004401781e90486017c34385b1043a4a4c3b787d10062057425882228063007c0088243005e07a410e80fb09c21504233805f0af601142d892930ee22044242835f0ece1db47c781210d0e11742538bcd00622fcc61689211b4a01540b682d503de3bc419c86db0b324bb471a8e330492049c03c824b0dbe1bc40a482c0805f00fc7aa801f043a136401f82e1005e1c8c00882430a821c84343804d188a117402c802f003e015c0b682490022090c2a081930445015e146803e809b007c01f82e10022090c0318c94807f15ec00f804d005e1c8c5f3868700ae00fc622404d803e087426c85590022090c2a0802f0e4611a43b788370b0a2f9c2bd8057188a369402a8067013500be0268f55003e0134170806108ba004412185410e420874017805988ce136431b80930a224a8c9a386fb0bee1a5c1c386af06be08dc987402f803e087426c801f049201340088243005e05b42a0819300b10136030801f0af62f343438069043a00fe0268249089e00fa034c01f0af61c840308687179a11740088243005e05b42a08559094e136423386a3259e03fc409876d0ee21dbc34b8f8f1022))) (q (q (ReplayFast.packedGroup 6 0xb461e8015009e00dc00a89451f4e2fdc394846323ba47bc5188fad004626ec166802b06822e6c61887cf019e1e7c3d886031551008e394856f09f2008c35f847f099d00de61e802d805a489400a402d802a475c00a8037005a00fc00081c512dd00fe58280150a021cb4231832b05ae30cc55681ad005628c2016c02d006e26ea016c02d160900de8ee8014805b0b5c5ab8315019e30da011c52b0b39003684b806b22010016006803100060014011912d007600dc0178041059644b408782e1047e010c97f8f231e25008e00280390046006401e8037005e0c5c01f4023820a00f401b80270cb603cc01992bb10fe1e9400b863f005d003601b8005005a0064006804d006604bc02b8039062e008c01386b1064a00bc14a803c8047316401e8317006e0c94019812f0d5e008a02bc033006e0014166800300820c7c64c803500ae009c2bb833d2202075492d80cb00e9015e1788fc324990136016801900ae00b400c803d000a00e418b800d006e0134013865b005e127c3e7879f0c7e005a026c03d006e0c9462c90970d5e049c011c295005d0036016801900461c8401b8005059a003401985630d624b6c173804c801b1c8401b800500b2053400685b7007901662b38037000a0b3401c8317257e196c01e4057829a000a016c007006e0b3401e8465002d008e39380268013002401683350045002619583270011015602a83ed1f4a170202ac3ed00aa0ed41ce8d8e80ab360c1d48f4880a714b487940518e5247c2027c7290b41013619582c88097021c0468187031a037406b8050808f0e2451940458d62196c7b982f520a5010e1af81751a1a00541b080348003000402d4041800247ca01ec001176d00ee0008c428073000452140378002300a01ac001189500ce0008c4e806300044e7402f80022c52016c0011729008e0008c2a801300045dc4007800230a40048035000200dc60b8c2900622a8c0048033181e118c01689b50a02307c003880d102a008c0178127212e30b201bc001185200c40e28aa2806300b44da800100762fcc0188c2d0d620cbc0048c29012200da018c03b17e60cbc25382870aca00240198c0f006226d462f877d0e860e2401c40078012135c0198c0f183e001c23383610a8605ac516403b8066303c1c4800118521594004850f128a26d4616812d052600e600084d7185212e423380378a02307a00ec5610e2621f443f87430e8a042c25b40098002475c61440078012000461480bd0736001c2a6803723b246c400e4037800230a42a680bd084614c400e4009800230a42a68c17183e47b4616802f24463092003c0011852002c00380370012303c058808f1dee012428592448013000401c8aa3006e3094003800b001230a42a680b105523bdc60f803b021a03944da80c3025a42fc61681cf0efa1d0c0114037800230a42a6856d006e167a01cc001041630a201bc00109f230a201ac4f9184900ce0009055185100be00084051852118c0198aa3005a2e5c02d865b000213742a18c290e5a012c0d68c0f145a03ec01740338002150c23383fd080a158c37f8c2908c6068c3e288170e5a477402d812d0046012c6074031800230a4231856f23da474c8fa83cd0a76143460b8c1f08ce00046078c29172e15940d184a7047a0ff4064844b071234540b7402d80024774614402b862e433494a40278002314a011c56108ce136c65740038002000a00cc0011585005e0008b6c802b000461d400d80022f8a002cc29000300ac00c8017002a0004011802708121f443b7925314210006006802b0202058400b845d000a008c013800d0056040400b88c305f60cac2ae804f02c200640f58001008e32dc290806d011e0362000c02b0032005c00a8001172e07ac18980cc80570064021402780322e5a011c0310033008c00c855d002e00540008027006600048d9887b0ede494c5164027801a008c0808161002e00dc00680230202058400c855d002e0054000803508ba230c7398cb705f600ac713802d004e220c3a4840918364de4036803b01b100b600b80230032157400a80010b0e045c998402b800223c2013c00123650016002807680470064000802d136a00ac4c84019801a008c00b80150002009c00c87050fa21dbc9298a44804f009c00680230202058400b8037800a117403b40278046005c00a855b001a30b462683270a7a009a011c017001a000402089d0803300346164017802e29ec000802d00be005c54580230032157400b8001154600ce32d83d28047005c000802d12e9006601b8017807a005c0cf855f0002011400c85410065006600b8a11002e00f4022804d033e000401c800d009e2ecc00c8b970db21f3c3eb8f8f100a2e840118d1c809f000401a404d83d60cdc5d7855f033e009c5cb4047833e2eb40138b92808b005c021c001005a267a01ec031002f000400b803c804f0c4c013403d8666157c000802d00be003461689d1007a2f9a00cc0bd08ae006201ec31305a6028201bc00d158d00ce0689252806300345dd402780020f82006c00103320032010c727053d00360068015001a2a2c0108001006a00b4006855f20d6268c5f0868b0bb22f0a010cbcd001b009c3938161001a097c381802103520cf4632818f25ba316484b865d009d00964f08a0f08ca27fa010c031001a000401384f70022) (ReplayFast.packedGroup 5 0x295a00cc50b006d005e8f38aba8027013c001400b80060014287800a801b116c73980bd0025002e00b800b1322006c4cf400b800225d2002d1d70005000600190550032477400085710016118c104936b001a001c00e82d7000a2d940568c3e803b2c2c0568ad2801b000c23185710e5a168c29d801923ba000482a800d00164dac00e80070b864cec3b787d106820b5c585401d8006118c2b8872d0b4614ec912905523ae135c00c91dd00020034104800b003a0ce4814801f01ae034c010401da6d60104014801d166e2b3459d802d85ae001200ed36b003a0b340158b64803b2d4400e8b4a80530104014401d8d6200b45c880550cb600fc00e402d81f60bc496281b68053001c64982d7059a2bc2010cdc11b86010c6964019838a000a005c00300160a14500400b80060714001872d0006118c00591f10001002e00185710016034c0ec833921d6118c0d68161002a3ef414c80c0802b4894001400b8016000c23185a509ae15c42d18549035a008400c80e5018600a49248339236e075c0008127005a00545038a27145608c419a83fd00aa158c31d401582d20052016ca3d147229041fe8055008e21d200aca110cb641643d18a3713e628ec51f87f300aa00dc011803f002900a6001800b08c6039406185a509ae15c42d18549035a008400c91dd244a00040148a23005a28f451c8a4107fa0154023812f10e900b65088045147d00a601489ed059e2882014c2d7059a27aa005c00308c616942b8802101ae012c87581d900160ce4912926e804341540014019800611cc0b8800d000611cc028400d8006084c84b813f08e600348fa91ed0e5600a42a482b325de00b2009c54b0b46014c2d291b11f960124009401793a200c48fa80008027140428591d8801308c405391f90c21001600980370b31000e004803b000a00cc001801700b20082004c003001200bc00bc019002e00f2017c2190009005e00b8007006609aa004c00300e2001c0188009006600e401a82d7005d00d680a9294804f49748d08d2900590086003803d002e376401c40098066000c0028035000e3b740108009068e1f3c43b803d2366009a01ac003193200d202bc2d708c900ce3908003005e001c01e8005002e0c5419382dd04a60a7c013805702a6086419c80330062158c16b8059007206841a081570f9e21dc3cf865b25bd016619c82eb021214a40eb81d90296034c08c40578032000c3908005053e009c01e801b002d00561e2801480ab112c00a404d876a0052021c3a9002901069ba81aa8027139c00a400b8016004c04a403f8712005201bc07b002900b61f980550029008e1b08015981e)) (q (ReplayFast.packedGroup 4 0x3607a84d7001a31c416e82810de204ac57680270c81003e194800b002a00241b4800f1f1e1f3c1a083c7062a2cba007c0150012003c80e8b20801f0054004800b06d2003c2328b76801f001426b800b002a00241b483151bce1f4c3b3800f01fa05f4001846500322b5a007c3290016000c008854d002a00245b18bdb078e1f3c3e88f8f0f36118c8f78b0d001e2eb462481ef18f6185c2b5820c8023005c0058009002a004c4f882d70021004e00d80050006142c00b801500123b74005801d00262d8a00ec02d1625006e00280030a16005c76e80150012002c00089e1157600b452940178002002c0048015153e2d2c60d8a2b12921db47c7838a8023005c000801500120044005401780020054004800b16c62aec009cb0d00ae2eb2008c39f00560092006cd451d0e01347424009800e002c00080030022003416b8a5713e62b4c56d812d23de0022006c01100061cb4003846300160004009854d23de00342d185a520aa479c2ab84d706f6005c53d8ac7156a2aec01f86ff0cb60ff42a1802300aa119c684818a802f04b40678c7106224702009cedd019e278a008c003000e002c00083170026033c008802b002d004e003800b00020b5c00d9295003a04b45878ad315b6004c004c009162d00760008a5680370b5c3b68f8f26be) (ReplayFast.packedGroup 1 0xc8f38007002a00240008abf0006004400280150012002c0078071200e038406e854d19fa142c3968f230b46155c00682d71625))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28414 : (runProg 6 (evenMask 217) (s28414,get4 s28414 0) p28414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h62 h72 h80 h88 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u86 86),(R (R (R Z5100 u62 62) u86 86) u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1906 109),(R (R Z5696 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z165,Z3885,Z165,Z165⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R u120 Z2887 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z483,(R (R (R Z4416 u62 62) u87 87) u126 126),Z483,Z483⟩,⟨(R u93 Z1487 93),(R Z5375 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2280 124),Z6426,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7551,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z594,(R Z4942 u84 84),Z594,Z594⟩,⟨Z1761,(R Z5523 u87 87),Z1761,Z1761⟩,⟨Z2452,Z6841,Z2452,Z2452⟩,⟨Z3465,Z7816,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R Z5127 u96 96),Z999,Z999⟩,⟨Z1971,(R Z5737 u96 96),Z1971,Z1971⟩,⟨Z2628,Z7169,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,(R Z5263 u96 96),Z1382,Z1382⟩,⟨Z2186,Z6226,Z2186,Z2186⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7455 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z508,Z4556,Z508,Z508⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R Z5425 u86 86) u87 87),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2305 45),Z6615,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3264,Z7600,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4978 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1821,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1821,Z1821⟩,⟨(R Z2484 u80 80),Z6864,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5182,Z1167,Z1167⟩,⟨(R u39 Z1999 39),(R (R Z5805 u62 62) u126 126),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2720 113),Z7277,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4227,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1412,Z5302,Z1412,Z1412⟩,⟨Z2220,(R (R Z6313 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3032 124),(R (R Z7475 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z544,Z4674,Z544,Z544⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5452 u62 62) u86 86) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2333 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z7718,Z3328,Z3328⟩⟩,⟨⟨Z722,Z5023,Z722,Z722⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,(R Z5212 u86 86),Z1309,Z1309⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5978,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z7402 u16 16) u80 80),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4330 u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u124 Z1455 124),(R Z5346 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2249,(R (R Z6342 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3090 124),Z7496,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z565,Z4915,Z565,Z565⟩,⟨Z1723,(R Z5480 u86 86),Z1723,Z1723⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6802,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,Z7775,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5067,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R (R Z5641 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6995,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R Z5105 u87 87),Z959,Z959⟩,⟨Z1936,(R Z5708 u96 96),Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7090,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4055,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨Z2164,Z6102,Z2164,Z2164⟩,⟨(R u49 Z2907 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z491,(R (R Z4507 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1491 93),(R Z5385 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2284 124),Z6537,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3211,Z7557,Z3211,Z3211⟩⟩,⟨⟨Z601,(R Z4953 u86 86),Z601,Z601⟩,⟨(R u39 Z1770 39),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2459 u16 16),Z6847,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3491,Z7845,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z5141 u96 96),Z1009,Z1009⟩,⟨Z1975,(R (R (R Z5745 u62 62) u96 96) u126 126),Z1975,Z1975⟩,⟨(R Z2652 u60 60),(R (R Z7192 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z256,Z4152,Z256,Z256⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨(R u124 Z2987 124),(R (R Z7460 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z513,(R (R Z4583 u62 62) u126 126),Z513,Z513⟩,⟨(R u29 Z1556 29),(R Z5431 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),Z7612,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5000 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1825,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z6870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5195 u84 84),Z1174,Z1174⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7300 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4246 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1416,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1416,Z1416⟩,⟨Z2235,(R (R Z6318 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3043,(R (R Z7479 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z548,Z4692,Z548,Z548⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5457 u86 86) u96 96),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2356 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z7735,Z3339,Z3339⟩⟩,⟨⟨(R Z746 u16 16),Z5041,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1846,(R Z5599 u96 96),Z1846,Z1846⟩,⟨(R u113 Z2513 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R Z5217 u86 86),Z1317,Z1317⟩,⟨(R u45 Z2090 45),Z5998,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2872 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z429,(R Z4350 u86 86),Z429,Z429⟩,⟨(R u29 Z1470 29),(R (R Z5352 u84 84) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,(R (R Z6347 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u124 Z3094 124),Z7517,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z573,(R Z4923 u87 87),Z573,Z573⟩,⟨Z1734,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1734,Z1734⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6811,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3437,Z7786,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5074 u84 84) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5653 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7010,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5113 u62 62) u87 87) u126 126),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1943,(R Z5716 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z7122,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,(R Z4079 u96 96),Z182,Z182⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,(R Z4519 u96 96),Z498,Z498⟩,⟨Z1500,(R Z5403 u84 84),Z1500,Z1500⟩,⟨(R u124 Z2288 124),Z6558,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3235,Z7566,Z3235,Z3235⟩⟩,⟨⟨Z611,(R (R (R Z4964 u62 62) u86 86) u126 126),Z611,Z611⟩,⟨(R Z1812 u103 103),(R (R Z5535 u87 87) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2467,Z6851,Z2467,Z2467⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1983 39),Z5768,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2660 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4182 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨Z2203,(R (R Z6295 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3018,(R (R Z7464 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z524,Z4599,Z524,Z524⟩,⟨(R u29 Z1566 29),(R Z5438 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z6720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7623,Z3318,Z3318⟩⟩,⟨⟨(R Z692 u16 16),(R Z5006 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1829,(R Z5571 u87 87),Z1829,Z1829⟩,⟨(R u49 Z2496 49),Z6880,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1261 29),(R Z5201 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R (R Z5862 u62 62) u126 126),Z2041,Z2041⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7306 u16 16) u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4256 u84 84) u86 86),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1424,(R (R Z5322 u84 84) u86 86),Z1424,Z1424⟩,⟨Z2239,(R (R Z6323 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 Z3080 124),(R (R Z7485 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z556,(R (R Z4704 u62 62) u126 126),Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5463 u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,Z7747,Z3357,Z3357⟩⟩,⟨⟨Z768,(R (R Z5056 u62 62) u126 126),Z768,Z768⟩,⟨Z1850,Z5616,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6953,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R Z5224 u87 87) u96 96),Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2878 120),(R (R Z7410 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4364 u62 62) u86 86) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,Z6357,Z2270,Z2270⟩,⟨(R u124 Z3098 124),Z7524,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨Z1750,(R (R (R Z5508 u62 62) u86 86) u126 126),Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6829,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,Z7797,Z3454,Z3454⟩⟩,⟨⟨Z895,(R Z5082 u84 84),Z895,Z895⟩,⟨Z1866,(R Z5658 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7033,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z5118,Z992,Z992⟩,⟨Z1961,(R Z5724 u96 96),Z1961,Z1961⟩,⟨(R u113 Z2615 113),Z7151,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,(R Z5258 u96 96),Z1370,Z1370⟩,⟨Z2182,Z6194,Z2182,Z2182⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7451 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z502,(R Z4531 u96 96),Z502,Z502⟩,⟨(R u29 Z1505 29),(R (R Z5419 u86 86) u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6580,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3259,Z7583,Z3259,Z3259⟩⟩,⟨⟨Z615,(R Z4970 u87 87),Z615,Z615⟩,⟨(R Z1817 u103 103),(R (R Z5541 u87 87) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2475,Z6857,Z2475,Z2475⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u24 24),Z5164,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1990 39),Z5778,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2682 49),Z7222,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4204,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1408,Z5292,Z1408,Z1408⟩,⟨Z2211,(R (R Z6309 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3028 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z539,Z4651,Z539,Z539⟩,⟨(R u93 Z1591 93),(R Z5444 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2328 109),Z6742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3324,Z7688,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u80 80),Z5012,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1833,(R Z5580 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R (R Z5208 u86 86) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2070 120),Z5962,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2806 39),Z7382,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1437 u60 60),(R (R Z5335 u84 84) u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2243,(R (R Z6331 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 Z3085 124),Z7490,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z561,Z4904,Z561,Z561⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5472 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6797,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3410,Z7753,Z3410,Z3410⟩⟩,⟨⟨(R Z774 u80 80),Z5060,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1854,Z5624,Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6962,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1333,(R Z5229 u87 87),Z1333,Z1333⟩,⟨Z2144,Z6034,Z2144,Z2144⟩,⟨(R u120 Z2883 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z471,(R Z4386 u87 87),Z471,Z471⟩,⟨(R u29 Z1483 29),(R (R Z5367 u84 84) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2274 124),Z6385,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3102 124),Z7533,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4938 u84 84) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z5516 u87 87),Z1755,Z1755⟩,⟨(R Z2433 u103 103),Z6834,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3460,Z7803,Z3460,Z3460⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5091 u86 86) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1870,Z5673,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R Z5101 u86 86),Z936,Z936⟩,⟨(R Z1920 u103 103),(R (R Z5700 u62 62) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),Z7082,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3886,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1348,Z5238,Z1348,Z1348⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨Z2893,(R (R Z7422 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z486,(R Z4427 u96 96),Z486,Z486⟩,⟨(R u93 Z1488 93),(R Z5376 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2281,Z6502,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7552,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z595,(R (R (R Z4950 u62 62) u84 84) u126 126),Z595,Z595⟩,⟨Z1762,(R Z5525 u87 87),Z1762,Z1762⟩,⟨Z2456,Z6842,Z2456,Z2456⟩,⟨Z3467,Z7823,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5136 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1972,(R Z5738 u96 96),Z1972,Z1972⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7173 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,Z4123,Z244,Z244⟩,⟨Z1383,(R (R (R Z5266 u62 62) u96 96) u126 126),Z1383,Z1383⟩,⟨Z2187,(R (R Z6235 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z2975 124),(R (R Z7456 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,Z4564,Z509,Z509⟩,⟨Z1553,(R (R Z5426 u86 86) u87 87),Z1553,Z1553⟩,⟨(R u45 Z2306 45),Z6627,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z7604,Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4989 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1822,(R Z5552 u87 87),Z1822,Z1822⟩,⟨(R Z2485 u80 80),Z6865,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),(R (R Z5185 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2001 39),(R (R Z5809 u62 62) u126 126),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2731,(R (R Z7296 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4229,Z300,Z300⟩,⟨Z1413,(R (R Z5305 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2224,(R (R Z6314 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3033 124),(R (R Z7476 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z545,(R (R Z4687 u62 62) u126 126),Z545,Z545⟩,⟨(R Z1628 u24 24),(R Z5453 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2334 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z7722,Z3333,Z3333⟩⟩,⟨⟨Z724,(R (R Z5027 u62 62) u126 126),Z724,Z724⟩,⟨Z1838,(R (R Z5596 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1310,(R Z5213 u86 86),Z1310,Z1310⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5986,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2867 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4334 u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5347 u84 84),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2253,(R (R Z6343 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u124 Z3091 124),Z7500,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z567,(R (R Z4919 u62 62) u126 126),Z567,Z567⟩,⟨Z1729,(R Z5488 u86 86),Z1729,Z1729⟩,⟨(R u45 Z2394 45),Z6805,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z7776,Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5071 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R (R Z5645 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z7003,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z5106 u87 87),Z960,Z960⟩,⟨Z1937,(R Z5710 u96 96),Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z7094,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z176,Z4056,Z176,Z176⟩,⟨Z1356,(R (R Z5245 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2170,(R (R Z6110 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,(R (R Z4508 u62 62) u126 126),Z492,Z492⟩,⟨(R u93 Z1492 93),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2285 124),Z6539,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3216,Z7560,Z3216,Z3216⟩⟩,⟨⟨Z605,(R (R Z4955 u86 86) u96 96),Z605,Z605⟩,⟨Z1789,(R Z5531 u87 87),Z1789,Z1789⟩,⟨(R Z2460 u16 16),Z6848,(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),(R Z5142 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1976,(R Z5746 u96 96),Z1976,Z1976⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7193 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z264,Z4156,Z264,Z264⟩,⟨Z1391,Z5272,Z1391,Z1391⟩,⟨Z2197,Z6282,Z2197,Z2197⟩,⟨(R u124 Z2988 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z518,(R (R Z4584 u62 62) u126 126),Z518,Z518⟩,⟨(R u29 Z1557 29),(R Z5434 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3298 120),Z7617,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5002 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1826,(R Z5558 u87 87),Z1826,Z1826⟩,⟨(R u49 Z2492 49),Z6873,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R (R Z5197 u84 84) u96 96),Z1254,Z1254⟩,⟨(R u39 Z2031 39),(R (R Z5845 u62 62) u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2757 u56 56),(R (R Z7301 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4247 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1418,(R (R Z5314 u84 84) u86 86),Z1418,Z1418⟩,⟨Z2236,(R (R Z6320 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3044,(R (R Z7481 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z550,(R (R Z4701 u62 62) u126 126),Z550,Z550⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5458 u86 86) u96 96),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2357 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,Z7740,Z3351,Z3351⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5045 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1847,(R Z5603 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2514 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1318,(R (R (R Z5220 u62 62) u86 86) u126 126),Z1318,Z1318⟩,⟨(R u109 Z2110 109),Z6000,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7407 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4352 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),(R Z5353 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2266 u60 60),(R (R Z6348 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3095 124),Z7518,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z574,Z4924,Z574,Z574⟩,⟨Z1735,(R Z5498 u86 86),Z1735,Z1735⟩,⟨(R u45 Z2398 45),Z6812,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3439,Z7790,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,(R Z5654 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z7011,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R Z5114 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1945,(R Z5718 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z7123,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4080 u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1362,Z5249,Z1362,Z1362⟩,⟨Z2178,Z6146,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,(R Z4520 u96 96),Z499,Z499⟩,⟨(R u29 Z1501 29),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2290,Z6562,Z2290,Z2290⟩,⟨Z3237,Z7578,Z3237,Z3237⟩⟩,⟨⟨(R Z612 u80 80),(R Z4965 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z5536 u87 87) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2469,Z6852,Z2469,Z2469⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5156,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u39 Z1984 39),(R (R Z5772 u62 62) u126 126),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2662 124),Z7204,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4183 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1402,Z5280,Z1402,Z1402⟩,⟨Z2205,(R (R Z6298 u16 16) u80 80),Z2205,Z2205⟩,⟨(R Z3021 u60 60),(R (R Z7466 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z525,(R (R Z4615 u62 62) u126 126),Z525,Z525⟩,⟨(R u29 Z1567 29),(R (R (R Z5441 u62 62) u86 86) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7624,Z3319,Z3319⟩⟩,⟨⟨(R Z694 u16 16),(R Z5007 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1830,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2497 49),Z6882,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5202 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5868 u62 62) u126 126),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2787,Z7319,Z2787,Z2787⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4262 u84 84),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1425,(R (R (R (R Z5325 u62 62) u84 84) u86 86) u126 126),Z1425,Z1425⟩,⟨Z2240,(R (R Z6326 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3081 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z557,(R (R Z4730 u62 62) u126 126),Z557,Z557⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5467 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,Z7748,Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R Z5057 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1851,Z5618,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6954,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R Z5225 u87 87),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7412 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z455,(R Z4375 u87 87),Z455,Z455⟩,⟨(R u29 Z1476 29),(R (R Z5363 u84 84) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2271 124),Z6358,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3099 124),Z7525,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z581,Z4931,Z581,Z581⟩,⟨Z1751,(R Z5511 u87 87),Z1751,Z1751⟩,⟨(R u109 Z2420 109),Z6830,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3455,Z7798,Z3455,Z3455⟩⟩,⟨⟨Z906,(R (R (R Z5086 u62 62) u84 84) u126 126),Z906,Z906⟩,⟨Z1867,(R (R (R Z5661 u62 62) u96 96) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z5120,Z993,Z993⟩,⟨Z1962,(R Z5732 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2616 113),Z7157,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,(R Z5259 u96 96),Z1374,Z1374⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7452 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z503,(R (R (R Z4546 u62 62) u96 96) u126 126),Z503,Z503⟩,⟨(R u29 Z1506 29),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2300 45),Z6595,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3260,Z7587,Z3260,Z3260⟩⟩,⟨⟨(R Z616 u80 80),(R Z4972 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1818,(R Z5544 u87 87),Z1818,Z1818⟩,⟨Z2478,Z6858,Z2478,Z2478⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),(R (R Z5176 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z5781 u62 62) u126 126),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2713 113),Z7238,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4211 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,(R (R Z5296 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2212,(R (R Z6310 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u124 Z3029 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,Z4652,Z541,Z541⟩,⟨(R u93 Z1592 93),(R Z5447 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2329,Z6743,Z2329,Z2329⟩,⟨Z3325,Z7691,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5019 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1834,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R Z5209 u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2071 72),Z5966,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u39 Z2807 39),(R (R Z7398 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R Z4307 u62 62) u84 84) u126 126),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1442,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1442,Z1442⟩,⟨Z2244,(R (R Z6334 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u124 Z3086 124),Z7492,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z562,(R Z4907 u87 87),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5474 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6799,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3412,Z7758,Z3412,Z3412⟩⟩,⟨⟨Z776,(R Z5062 u96 96),Z776,Z776⟩,⟨Z1855,Z5632,Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6963,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z1336,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1336,Z1336⟩,⟨Z2150,(R (R Z6042 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z472,(R Z4402 u87 87),Z472,Z472⟩,⟨(R u93 Z1484 93),(R (R Z5368 u84 84) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2275,Z6393,Z2275,Z2275⟩,⟨(R u124 Z3103 124),Z7534,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4939 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1756,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1756,Z1756⟩,⟨Z2435,Z6838,Z2435,Z2435⟩,⟨Z3462,Z7807,Z3462,Z3462⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5093 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1871,(R (R Z5678 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2574,(R (R Z7076 u16 16) u80 80),Z2574,Z2574⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5103 u87 87),Z941,Z941⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z7084,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3888,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1349,Z5240,Z1349,Z1349⟩,⟨Z2158,Z6090,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,(R (R Z4463 u62 62) u126 126),Z488,Z488⟩,⟨(R u93 Z1489 93),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2282 124),Z6510,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7553,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R Z4951 u84 84),Z599,Z599⟩,⟨Z1763,(R Z5526 u87 87),Z1763,Z1763⟩,⟨(R Z2457 u16 16),Z6843,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3488,Z7829,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z1004,(R Z5138 u96 96),Z1004,Z1004⟩,⟨Z1973,(R (R (R Z5741 u62 62) u96 96) u126 126),Z1973,Z1973⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7188 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,⟨Z1384,(R Z5267 u96 96),Z1384,Z1384⟩,⟨Z2188,Z6254,Z2188,Z2188⟩,⟨(R u124 Z2976 124),(R (R Z7458 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z511,Z4567,Z511,Z511⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2308 45),Z6630,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),Z7607,(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4991 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1823,(R Z5553 u87 87),Z1823,Z1823⟩,⟨(R Z2486 u80 80),Z6868,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),(R (R Z5192 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2002 39),(R (R Z5816 u62 62) u126 126),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2734,(R (R Z7298 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z315 39),Z4234,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨Z2225,(R (R Z6315 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u124 Z3035 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z546,(R (R Z4688 u62 62) u126 126),Z546,Z546⟩,⟨(R Z1629 u16 16),(R (R Z5454 u86 86) u96 96),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2336 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,Z7733,Z3335,Z3335⟩⟩,⟨⟨Z741,Z5028,Z741,Z741⟩,⟨Z1840,Z5597,Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3852,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,(R Z5215 u86 86),Z1315,Z1315⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u120 Z2869 120),(R (R Z7404 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4336 u86 86),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,(R (R Z6344 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u124 Z3092 124),Z7513,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z568,Z4920,Z568,Z568⟩,⟨Z1730,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1730,Z1730⟩,⟨(R u45 Z2395 45),Z6807,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,Z7777,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5072,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,Z5646,Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z7008,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5108 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1938,(R Z5711 u96 96),Z1938,Z1938⟩,⟨(R u49 Z2591 49),Z7102,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4065 u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1357,Z5246,Z1357,Z1357⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨(R u113 Z2927 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,(R Z4515 u96 96),Z496,Z496⟩,⟨(R u93 Z1494 93),(R Z5397 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2286,Z6542,Z2286,Z2286⟩,⟨Z3232,Z7563,Z3232,Z3232⟩⟩,⟨⟨Z606,(R Z4957 u86 86),Z606,Z606⟩,⟨Z1799,(R (R Z5532 u87 87) u96 96),Z1799,Z1799⟩,⟨(R Z2461 u16 16),Z6849,(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),(R (R (R Z5146 u62 62) u96 96) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u39 Z1978 39),(R (R (R Z5752 u62 62) u96 96) u126 126),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7194 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z267,Z4164,Z267,Z267⟩,⟨Z1394,(R (R Z5275 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2198,Z6286,Z2198,Z2198⟩,⟨(R Z2997 u126 126),(R (R Z7462 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R u29 Z1564 29),(R Z5436 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7618,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5003 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1827,(R Z5566 u87 87),Z1827,Z1827⟩,⟨(R u49 Z2493 49),Z6874,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3564⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R u29 Z1255 29),(R Z5198 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),(R (R Z5852 u62 62) u126 126),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2763 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4248 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1419,(R (R Z5315 u84 84) u86 86),Z1419,Z1419⟩,⟨Z2237,(R (R Z6321 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3051,(R (R Z7482 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z551,(R (R Z4702 u62 62) u126 126),Z551,Z551⟩,⟨Z1659,(R (R Z5459 u86 86) u96 96),Z1659,Z1659⟩,⟨(R u109 Z2359 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,Z7741,Z3352,Z3352⟩⟩,⟨⟨(R Z748 u16 16),Z5046,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1848,(R (R (R Z5606 u62 62) u96 96) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5221 u86 86),Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z6002,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7408 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4362 u62 62) u86 86) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),(R Z5357 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2267 u60 60),Z6349,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3096 124),Z7521,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z575,(R Z4926 u96 96),Z575,Z575⟩,⟨Z1736,(R (R (R Z5501 u62 62) u86 86) u126 126),Z1736,Z1736⟩,⟨(R u109 Z2409 109),Z6813,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z7793,Z3451,Z3451⟩⟩,⟨⟨Z883,(R (R Z5077 u84 84) u96 96),Z883,Z883⟩,⟨Z1864,(R Z5656 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z7015,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R Z5116 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1946,(R Z5719 u96 96),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z7144,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4086,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1365,(R (R Z5256 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2179,Z6158,Z2179,Z2179⟩,⟨Z2942,(R (R Z7446 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z500,(R Z4527 u96 96),Z500,Z500⟩,⟨(R u29 Z1502 29),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z6571,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3242,Z7580,Z3242,Z3242⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4968 u87 87) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5537 u87 87) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2472,Z6855,Z2472,Z2472⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5158,Z1102,Z1102⟩,⟨(R u39 Z1987 39),Z5773,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7208,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4184 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1406,(R (R Z5283 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2209,(R (R Z6299 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R (R Z7467 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4616 u62 62) u126 126),Z531,Z531⟩,⟨(R u29 Z1568 29),(R Z5442 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z6737,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7626,Z3320,Z3320⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5010 u62 62) u96 96) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1831,(R Z5576 u87 87),Z1831,Z1831⟩,⟨(R u49 Z2500 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5203 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2068 120),Z5954,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u39 Z2801 39),Z7363,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4275 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1427,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1427,Z1427⟩,⟨Z2241,(R (R Z6328 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 Z3083 124),(R (R Z7487 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z559,(R (R Z4731 u62 62) u126 126),Z559,Z559⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5468 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2381 u126 126),Z6793,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3373,Z7749,Z3373,Z3373⟩⟩,⟨⟨(R Z772 u80 80),(R Z5058 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨Z2522,Z6960,Z2522,Z2522⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R Z5226 u87 87),Z1328,Z1328⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7413 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z459,(R (R Z4379 u87 87) u96 96),Z459,Z459⟩,⟨(R u29 Z1477 29),(R (R Z5364 u84 84) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z6362,Z2272,Z2272⟩,⟨(R u124 Z3100 124),Z7526,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z585,(R (R Z4935 u62 62) u126 126),Z585,Z585⟩,⟨Z1752,(R Z5512 u87 87),Z1752,Z1752⟩,⟨(R u109 Z2421 109),Z6831,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3456,Z7799,Z3456,Z3456⟩⟩,⟨⟨Z907,(R (R Z5088 u86 86) u87 87),Z907,Z907⟩,⟨Z1868,(R Z5662 u96 96),Z1868,Z1868⟩,⟨(R u113 Z2556 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z5121,Z997,Z997⟩,⟨Z1963,(R Z5733 u96 96),Z1963,Z1963⟩,⟨(R u113 Z2617 113),Z7158,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4115 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,(R Z5261 u96 96),Z1375,Z1375⟩,⟨Z2184,Z6210,Z2184,Z2184⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7453 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z504,(R (R (R Z4547 u62 62) u96 96) u126 126),Z504,Z504⟩,⟨(R u29 Z1508 29),(R (R Z5422 u86 86) u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2301 45),Z6606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,Z7589,Z3261,Z3261⟩⟩,⟨⟨(R Z617 u80 80),(R Z4973 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1819,(R Z5545 u87 87),Z1819,Z1819⟩,⟨Z2482,Z6862,Z2482,Z2482⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),Z5177,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z5788 u62 62) u126 126),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2714 113),Z7239,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4214,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1410,Z5297,Z1410,Z1410⟩,⟨Z2214,(R (R Z6311 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u124 Z3030 124),(R (R Z7473 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,(R (R Z4667 u62 62) u126 126),Z542,Z542⟩,⟨(R u93 Z1595 93),(R Z5448 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2330 45),Z6763,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,Z7699,Z3326,Z3326⟩⟩,⟨⟨(R Z720 u80 80),Z5020,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1835,(R Z5587 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z5210 u86 86),Z1304,Z1304⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z5970 u16 16) u80 80),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2815 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u124 Z1443 124),(R (R Z5341 u84 84) u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2246,(R (R Z6338 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u124 Z3087 124),Z7494,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z563,(R Z4910 u96 96),Z563,Z563⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5476 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),Z6800,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5064,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z5636 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6966,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3883,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1344,(R Z5234 u87 87),Z1344,Z1344⟩,⟨Z2151,(R (R Z6043 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7418 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z475,(R (R (R Z4413 u62 62) u87 87) u126 126),Z475,Z475⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5371 u62 62) u84 84) u96 96) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2276 124),Z6406,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3104 124),Z7538,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4940 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1759,(R (R Z5521 u87 87) u96 96),Z1759,Z1759⟩,⟨Z2447,Z6839,Z2447,Z2447⟩,⟨Z3463,Z7811,Z3463,Z3463⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5095 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5687,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2575,(R (R Z7077 u16 16) u80 80),Z2575,Z2575⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R (R Z5104 u87 87) u96 96),Z942,Z942⟩,⟨Z1927,(R (R Z5707 u62 62) u126 126),Z1927,Z1927⟩,⟨(R u49 Z2586 49),Z7089,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4051,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨Z2159,Z6094,Z2159,Z2159⟩,⟨(R u49 Z2902 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,(R (R Z4464 u62 62) u126 126),Z489,Z489⟩,⟨(R u93 Z1490 93),(R Z5383 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2283,Z6518,Z2283,Z2283⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7556,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z600,(R (R Z4952 u86 86) u87 87),Z600,Z600⟩,⟨Z1765,(R Z5527 u87 87),Z1765,Z1765⟩,⟨(R Z2458 u16 16),Z6844,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3489,Z7831,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z5139 u96 96),Z1005,Z1005⟩,⟨Z1974,(R Z5742 u96 96),Z1974,Z1974⟩,⟨(R Z2651 u56 56),(R (R Z7191 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z255,(R Z4128 u84 84),Z255,Z255⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u124 Z2986 124),(R (R Z7459 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u29 Z1555 29),(R (R Z5430 u86 86) u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),Z6642,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7611,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4993,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1824,(R Z5554 u87 87),Z1824,Z1824⟩,⟨(R Z2487 u80 80),Z6869,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R (R Z5194 u84 84) u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2003 39),(R (R Z5841 u62 62) u126 126),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2753,(R (R Z7299 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4245 u62 62) u126 126),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1415,(R (R Z5312 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2233,(R (R Z6316 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3038,(R (R Z7478 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z547,Z4689,Z547,Z547⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5455 u86 86) u96 96),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2338 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7734,Z3337,Z3337⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5040 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1845,(R Z5598 u96 96),Z1845,Z1845⟩,⟨(R u113 Z2512 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R Z5216 u86 86),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7405 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4345 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R Z5351 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R (R Z6346 u16 16) u80 80),Z2257,Z2257⟩,⟨(R u124 Z3093 124),Z7516,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z569,(R Z4922 u86 86),Z569,Z569⟩,⟨Z1733,(R Z5493 u86 86),Z1733,Z1733⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6810,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5073 u84 84) u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1861,(R (R Z5652 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z7009,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5109 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1940,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z7120,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4067 u87 87),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1359,(R Z5247 u96 96),Z1359,Z1359⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z497,(R Z4516 u96 96),Z497,Z497⟩,⟨(R u93 Z1499 93),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2287 124),Z6546,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3234,Z7565,Z3234,Z3234⟩⟩,⟨⟨Z607,(R Z4960 u86 86),Z607,Z607⟩,⟨Z1800,(R (R Z5533 u87 87) u96 96),Z1800,Z1800⟩,⟨Z2466,Z6850,Z2466,Z2466⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),(R Z5147 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1980 39),(R (R Z5759 u62 62) u126 126),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7195 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4165,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1395,Z5276,Z1395,Z1395⟩,⟨Z2199,(R (R Z6294 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2999,(R (R Z7463 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4595,Z522,Z522⟩,⟨(R u29 Z1565 29),(R Z5437 u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6717,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7622,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z5005 u96 96),Z671,Z671⟩,⟨Z1828,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6877,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u29 Z1260 29),(R Z5199 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2035 39),(R (R Z5855 u62 62) u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2772 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4252,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1421,(R (R Z5320 u84 84) u86 86),Z1421,Z1421⟩,⟨Z2238,(R (R Z6322 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 Z3079 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z555,(R (R Z4703 u62 62) u126 126),Z555,Z555⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5462 u62 62) u86 86) u96 96) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,Z7742,Z3355,Z3355⟩⟩,⟨⟨Z750,(R (R Z5049 u62 62) u126 126),Z750,Z750⟩,⟨Z1849,(R (R Z5615 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z6949,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R Z5223 u87 87),Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6006,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4363 u62 62) u86 86) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R Z5358 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u60 60),Z6351,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3097 124),Z7522,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1749,(R Z5502 u86 86),Z1749,Z1749⟩,⟨(R u109 Z2411 109),Z6817,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩,⟨⟨Z894,(R Z5078 u84 84),Z894,Z894⟩,⟨Z1865,(R Z5657 u96 96),Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z7017,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z5117,Z991,Z991⟩,⟨Z1951,(R (R (R Z5723 u62 62) u96 96) u126 126),Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z7145,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z4087,Z194,Z194⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨Z2180,Z6170,Z2180,Z2180⟩,⟨Z2946,(R (R Z7447 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z501,(R Z4528 u96 96),Z501,Z501⟩,⟨(R u29 Z1503 29),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z6572,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3258,Z7582,Z3258,Z3258⟩⟩,⟨⟨(R Z614 u80 80),(R Z4969 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1815,(R (R (R (R Z5540 u62 62) u87 87) u96 96) u126 126),Z1815,Z1815⟩,⟨Z2473,Z6856,Z2473,Z2473⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5163 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u39 Z1989 39),(R (R Z5777 u62 62) u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7216,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z282,(R Z4199 u87 87),Z282,Z282⟩,⟨Z1407,Z5284,Z1407,Z1407⟩,⟨Z2210,(R (R Z6306 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3026 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4649,Z536,Z536⟩,⟨(R u29 Z1569 29),(R (R Z5443 u86 86) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z6741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z7629,Z3323,Z3323⟩⟩,⟨⟨Z696,(R Z5011 u96 96),Z696,Z696⟩,⟨Z1832,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2502 49),Z6900,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2069 72),Z5958,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u39 Z2803 39),Z7376,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4280 u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1430,(R (R Z5334 u84 84) u87 87),Z1430,Z1430⟩,⟨Z2242,(R (R Z6330 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u124 Z3084 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z560,(R (R Z4732 u62 62) u126 126),Z560,Z560⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5471 u62 62) u86 86) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,⟨Z3408,Z7750,Z3408,Z3408⟩⟩,⟨⟨(R Z773 u80 80),(R Z5059 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1853,(R (R Z5623 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6961,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1329,(R Z5228 u87 87),Z1329,Z1329⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7415 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z466,(R Z4382 u87 87),Z466,Z466⟩,⟨(R u29 Z1479 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2273,Z6378,Z2273,Z2273⟩,⟨(R u124 Z3101 124),Z7532,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4936,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1753,(R Z5515 u87 87),Z1753,Z1753⟩,⟨(R u109 Z2424 109),Z6833,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3458,Z7802,Z3458,Z3458⟩⟩,⟨⟨Z929,(R Z5089 u86 86),Z929,Z929⟩,⟨Z1869,(R (R Z5670 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,(R (R Z5125 u62 62) u126 126),Z998,Z998⟩,⟨Z1969,(R (R (R Z5736 u62 62) u96 96) u126 126),Z1969,Z1969⟩,⟨Z2626,Z7166,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4116 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z5262 u96 96),Z1381,Z1381⟩,⟨Z2185,Z6222,Z2185,Z2185⟩,⟨(R Z2970 u60 60),(R (R Z7454 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,(R (R (R Z4548 u62 62) u96 96) u126 126),Z507,Z507⟩,⟨(R u93 Z1532 93),(R (R Z5424 u86 86) u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2304 45),Z6608,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3263,Z7592,Z3263,Z3263⟩⟩,⟨⟨Z618,(R (R (R Z4977 u62 62) u87 87) u126 126),Z618,Z618⟩,⟨Z1820,(R Z5546 u87 87),Z1820,Z1820⟩,⟨(R Z2483 u80 80),Z6863,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,(R (R Z5181 u62 62) u126 126),Z1166,Z1166⟩,⟨(R u39 Z1998 39),(R (R Z5800 u62 62) u126 126),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2719 113),Z7242,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z4219,Z291,Z291⟩,⟨Z1411,(R (R Z5301 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2217,(R (R Z6312 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3031 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z543,(R (R Z4668 u62 62) u126 126),Z543,Z543⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5449 u86 86),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u45 Z2331 45),Z6778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,Z7711,Z3327,Z3327⟩⟩,⟨⟨(R Z721 u80 80),Z5022,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R u113 Z2508 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R (R Z5211 u86 86) u96 96),Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z5974,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2818 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4314 u86 86) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u124 Z1449 124),(R Z5343 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2247,(R (R Z6341 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3088 124),Z7495,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z564,Z4912,Z564,Z564⟩,⟨Z1712,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1712,Z1712⟩,⟨(R u45 Z2386 45),Z6801,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,Z7770,Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6994,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3884,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1345,(R Z5236 u96 96),Z1345,Z1345⟩,⟨Z2152,Z6049,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7419 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z478,(R (R (R Z4415 u62 62) u87 87) u126 126),Z478,Z478⟩,⟨(R u93 Z1486 93),(R (R Z5372 u84 84) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2278 124),Z6409,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7546,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z593,(R (R Z4941 u84 84) u96 96),Z593,Z593⟩,⟨Z1760,(R Z5522 u87 87),Z1760,Z1760⟩,⟨Z2449,Z6840,Z2449,Z2449⟩,⟨Z3464,Z7814,Z3464,Z3464⟩⟩,⟨⟨(R Z933 u84 84),(R Z5096 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z5691 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28414 ok28414)
