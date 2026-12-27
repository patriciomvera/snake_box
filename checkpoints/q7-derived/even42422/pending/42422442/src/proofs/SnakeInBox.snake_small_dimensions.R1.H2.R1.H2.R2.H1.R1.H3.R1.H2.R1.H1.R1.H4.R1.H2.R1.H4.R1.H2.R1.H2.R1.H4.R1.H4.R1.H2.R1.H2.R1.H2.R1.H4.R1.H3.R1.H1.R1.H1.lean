import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023792239) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 878296495940796446) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 963869287578779700) (lf 12953575599) (lf 12953575599)) (node (lf 6510321753) (lf 8707755005684329529380) (lf 6510321753) (lf 6510321753))) (node (node (lf 110512261111943) (lf 3195173) (lf 110512261111943) (lf 110512261111943)) (node (lf 90671650296583557193433100) (lf 1144046259834699888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972891882211819656) (lf 936833944040112140) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6912794663) (lf 134154378182736) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320616) (lf 131952938975276) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 13959913552) (lf 14295916691) (lf 14295916691)) (lf 140203907735783)) (node (node (lf 84122774184073) (lf 12080930868) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937331224) (lf 7379409281792660979736) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272277) (lf 9445669791436188024844) (lf 15101272277) (lf 15101272277)) (lf 2007157))) (node (node (node (lf 1597579) (lf 70926084087873) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 123158389915744) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728433) (lf 1080980470076670036) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942032) (lf 130853024677926) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 86871887822876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 140753863966836) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864357) (lf 116560312827956) (lf 64325255864357) (lf 64325255864357)) (node (lf 990910679573217428) (lf 1071971070926241872) (lf 990910679573217428) (lf 990910679573217428)) (lf 70926084202605)) (node (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 101165002326036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023543))) (node (node (node (lf 738671712145571973) (lf 17248821441) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128105521160359) (lf 963869282075697204) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 7822284277342989189172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 135251742343216) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 3522871) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 95668115193886) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 972862741730230294) (lf 14027382927) (lf 14027382927)) (lf 15906726059)) (node (node (lf 118207768879239) (lf 3228023) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 7674512142180183867400) (lf 122610110881991) (lf 122610110881991)) (lf 132507192107241)) (node (node (lf 1302559) (lf 864774695835664408) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 6641611579735509680158) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9076536757075279380502) (lf 6241820749) (lf 6241820749)) (lf 16577896665))) (node (node (node (lf 10134610055) (lf 3227913) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 1144019866924638272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 698140414741495816) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 140749837434936) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 13423149128) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 972868789379727398) (lf 53331750395977) (lf 53331750395977)) (lf 16175177933)) (node (node (lf 31337759301653) (lf 10201096216) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 118756383326216) (lf 48934106603593) (lf 48934106603593)) (lf 141303419314353)) (node (node (lf 6510092313) (lf 878297595318222876) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 7822338308443889827870) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 135249997512726) (lf 6510338079) (lf 6510338079)) (lf 17248755897)))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186097745982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 918821190502998046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 864791195288076342) (lf 12819292319) (lf 12819292319)) (node (lf 8657838169) (lf 9002983975657512042532) (lf 8657838169) (lf 8657838169))) (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238057828838834188) (lf 94568200896536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874766045320) (lf 1071941932861472780) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257831) (lf 129756868477016) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525703317) (lf 3490135) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564863656) (lf 105564793733166) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1744981) (lf 15838961772) (lf 1744981) (lf 1744981)) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 1008898685709058072) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 7969732108252646506510) (lf 14564368537) (lf 14564368537)) (lf 2007283))) (node (node (node (lf 1089541) (lf 17249067201) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 878307491996762156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 7084333445201925619756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 8707836071577133973542) (lf 876645) (lf 876645))) (node (node (lf 42333143932933) (lf 3211569) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189349415) (lf 98966515908636) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960662733) (lf 1153006726288506894) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 9076843028238220197958) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238650327059) (lf 3260777) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854716052) (lf 1071975468972752984) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 70926084202545)) (node (node (lf 1269907) (lf 16107044899) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 774711505353801756) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 9445561709443177447444) (lf 1810587) (lf 1810587)) (lf 17114783987))) (node (node (node (lf 2617319431) (lf 141303419248833) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 954870335600754742) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 9372026952319524274228) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 9445669811227397324848) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 109961766567966) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 747687708499165220) (lf 13624729743) (lf 13624729743)) (lf 1941613)) (node (node (lf 100615985488007) (lf 3449251) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 112163608428616) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 9445408580458776805384) (lf 118211661586583) (lf 118211661586583)) (lf 141303419363561)) (node (node (lf 999903581552459926) (lf 918841536568459288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 8855247890182446678046) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 96767089967126) (lf 15101305037) (lf 15101305037)) (lf 17249001657))) (node (node (node (lf 13355901063) (lf 3195149) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 1144024269602144328) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 891797947497889800) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 114362497499206) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3375437) (lf 12013723795) (lf 12013723795)) (node (lf 1369155863667154988) (lf 15033761888) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1513271052884082760) (lf 891809493645049904) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 15906676909)) (node (node (lf 48929945346057) (lf 13087506460) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 139652339056726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 135249057988616) (lf 48934106505241) (lf 48934106505241)) (lf 9445818464107210014896)) (node (node (lf 1368227) (lf 864776894858919964) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 8855401012569777553438) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 9445705825730765193238) (lf 15101321431) (lf 15101321431)) (lf 1108019664322756792)))) (node (node (node (node (lf 1335429) (lf 1153061708850118846) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1008913529518686238) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1008911880922333248) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490649) (lf 7969786164642314584102) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7379454317793297612932) (lf 3309863) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 105563317338136) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 698140415144149006) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 140751984918616) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626117) (lf 3440987) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 17180917787) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16040943791)) (node (node (lf 119309428007061) (lf 13423370312) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 7527136356769936703512) (lf 101717107875993) (lf 101717107875993)) (node (lf 8265118743802991411352) (lf 135249460641806) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2007269))) (node (node (node (lf 2483134469) (lf 141304358904033) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1080971124496269356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 8855247898978539700270) (lf 581699) (lf 581699)) (node (lf 843811) (lf 9076626843361478115376) (lf 843811) (lf 843811))) (node (node (lf 112710479093899) (lf 3391797) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 112160655638556) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769868) (lf 10403086356) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241449) (lf 9445705857616602398800) (lf 15638241449) (lf 15638241449))) (node (node (lf 84023517546404981246148614) (lf 3162479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 116560447045686) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1108013062084804712) (lf 65426915254295) (lf 65426915254295)) (lf 70926084186193)) (node (node (lf 85837127663780156267462668) (lf 17046986878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 8855220867485170778140) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 127553281785876) (lf 1728715) (lf 1728715)) (lf 17114783959))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 128105521225897) (lf 918839882200670272) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503777927) (lf 7896125303430559924288) (lf 15503777927) (lf 15503777927)) (node (lf 1597603) (lf 9445840948013237714992) (lf 1597603) (lf 1597603))) (node (node (lf 10671480971) (lf 3522875) (lf 10671480971) (lf 10671480971)) (node (lf 8781442908838841073806) (lf 123155906297886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 1044925283906158628) (lf 16040845455) (lf 16040845455)) (lf 132507057873101)) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 131954818023496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 96766150443016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 132507191877809)) (node (node (lf 4362330141) (lf 1080947480969371672) (lf 4362330141) (lf 4362330141)) (node (lf 4362575901) (lf 8855256897381701435422) (lf 4362575901) (lf 4362575901)) (node (lf 1810645) (lf 7305739397988488773654) (lf 1810645) (lf 1810645)) (lf 17248985321))) (node (node (node (lf 1188963496369373188) (lf 3162391) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8633859947400709554314) (lf 963886874261880899) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 698139315498287116) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 130855172161606) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3490125) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783081) (lf 98967589650476) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206729) (lf 12349300792) (lf 15101206729) (lf 15101206729)) (lf 1957999)) (node (node (lf 5972893717) (lf 1376419) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 5829873772398985314328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 9445804897225986129928) (lf 53332287234073) (lf 53332287234073)) (lf 7986913395)) (node (node (lf 10773132750418740527108) (lf 918841536836894748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 810742502201393196) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 108862657576996) (lf 1827031) (lf 1827031)) (lf 17248985325)))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 95668787241006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 70922862534705) (lf 1008916278968844360) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345441489) (lf 108862791794726) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9597722763) (lf 3440941) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 117657945423896) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 10403037198) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 135255768875116) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 1044943975603830854) (lf 119311307530389) (lf 119311307530389)) (lf 17114718383)) (node (node (lf 972878684850667668) (lf 14228414548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 6420178592157042720796) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 9445705821332718682126) (lf 778323) (lf 778323)) (lf 16443547829))) (node (node (node (lf 11074084997) (lf 2105569) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222823) (lf 900815593925050414) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 127555160834096) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 131951865233436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730827) (lf 792718756635082774) (lf 16040730827) (lf 16040730827)) (node (lf 8855486620552901755048) (lf 9445795934007196483672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87421443301511) (lf 3375473) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 139650191573046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 9445372551661757775880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 62129454063665)) (node (node (lf 990878240020267148) (lf 878287699444989976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 9371756723147742019612) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9002983966861419020308) (lf 1810525) (lf 1810525)) (lf 16577650871))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 963875879145463872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 8855446067257749012544) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3522881) (lf 11745222791) (lf 11745222791)) (node (lf 1450033) (lf 11678318638) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 792724804284579878) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 130307900154029)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 123158993305676) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7674674271766769500168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303419347153)) (node (node (lf 6510092319) (lf 711654507528044572) (lf 6510092319) (lf 6510092319)) (node (lf 12953559221) (lf 7822284265248361283614) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 118757322850326) (lf 1810589) (lf 1810589)) (lf 16443580601))) (node (node (node (lf 1188989885655097350) (lf 3473693) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 26941055082509) (lf 1144030862041055299) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 792718755963994124) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 118761215164496) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833321) (lf 112161729380396) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1107986673805738040) (lf 1728595) (lf 1728595)) (lf 13503521126143666995246)) (node (node (lf 3825410057) (lf 13087637548) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 7526974227183351070744) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 108861046964236) (lf 123709622509721) (lf 123709622509721)) (lf 16577880275)) (node (node (lf 99517413531813) (lf 1008892084880957468) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 1080958479844114476) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 129753378816036) (lf 1826975) (lf 1826975)) (lf 140753864720572))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634747998) (lf 90117) (lf 90117)) (node (lf 125905424130181) (lf 783713201077731358) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 1008905283852566580) (lf 12953575583) (lf 12953575583)) (node (lf 8657838173) (lf 8560262117887677497380) (lf 8657838173) (lf 8657838173))) (node (node (lf 92919001325701) (lf 3227941) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238059478307651620) (lf 85772107743256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 972862741059141644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040927463) (lf 135253889826896) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16309215443) (lf 14496235547) (lf 16309215443) (lf 16309215443)) (lf 16175194343)) (node (node (lf 101715094462613) (lf 12215148598) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405158271937314840) (lf 7526983234382605828120) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622493337) (lf 8560262104693537964044) (lf 123709622493337) (lf 123709622493337)) (lf 1675403390463279156))) (node (node (node (lf 1335443) (lf 2105599) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 783720904101576748) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197695665) (lf 1080987067146436704) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 135251071254566) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3408175) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 11275567132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153036) (lf 1071941932995690510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621357445551800392) (lf 140753998184566) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1237015) (lf 3178857) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 117659824472116) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1107999867945271376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856946225)) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 106115288604825) (lf 7822131141761518780444) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 7305739396888977145876) (lf 1827037) (lf 1827037)) (lf 69826975031351))) (node (node (node (lf 1105927) (lf 17248952545) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 1080971125033140276) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 8855301945472603127860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 140749300564016) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707914) (lf 3178809) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015240155303) (lf 98966650126366) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1044920335768289302) (lf 16040845521) (lf 16040845521)) (lf 16040943819)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 6789077433839769534472) (lf 135804250415303) (lf 135804250415303)) (lf 141303419363565)) (node (node (lf 2080563215) (lf 878307490654584856) (lf 2080563215) (lf 2080563215)) (node (lf 1564827) (lf 7084333437505344225310) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 6494001593950499291158) (lf 6241820701) (lf 6241820701)) (lf 16577896633))) (node (node (node (lf 11208351879) (lf 3260681) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 738675560167014408) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 9445669815625443835960) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3293511) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 13691584588) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843418185) (lf 1044926383417786406) (lf 62127843418185) (lf 62127843418185)) (lf 16175177901)) (node (node (lf 1677910025) (lf 13087473688) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 139652204838996) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 127552476479496) (lf 48934106603545) (lf 48934106603545)) (lf 132506789224625)) (node (node (lf 303139) (lf 878300893853155356) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 7896125284738862252062) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 140747555733526) (lf 8523604055) (lf 8523604055)) (lf 15638143161)))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 1008906383364194358) (lf 17114325175) (lf 17114325175)) (node (lf 8657838161) (lf 9076770951952484466724) (lf 8657838161) (lf 8657838161))) (node (node (lf 756688309476966532) (lf 3211559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238059478307602444) (lf 95667712540696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 1098963530625744908) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 130856380121176) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3539287) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 15973179502) (lf 64327403610133) (lf 64327403610133)) (lf 16175194287)) (node (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 6641611576436974796824) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 7969822180245194080270) (lf 15101272265) (lf 15101272265)) (lf 16443662549))) (node (node (node (lf 872488965) (lf 17249067249) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 900827139401121836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151792) (lf 8855220876281263800364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942181) (lf 9445705834526858215462) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3244337) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 698140415546802196) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257833) (lf 8707836094666878156880) (lf 15638257833) (lf 15638257833))) (node (node (lf 47832447049751) (lf 3309929) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 105565330604086) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1108004265991782488) (lf 1761367) (lf 1761367)) (lf 62129856716849)) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 1080956280015552540) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 108861583835156) (lf 1827027) (lf 1827027)) (lf 16577880279))) (node (node (node (lf 4764803079) (lf 3162371) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 1080971125167358006) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 7527136373262611120182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 8560262124484747264048) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3391803) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 11007123492) (lf 16040845511) (lf 16040845511)) (lf 62129722466349)) (node (node (lf 118208171532423) (lf 3187075) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 116561655005256) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 90169080578056) (lf 135804116164759) (lf 135804116164759)) (lf 132507192074449)) (node (node (lf 999903581552459918) (lf 954846689523949592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 9371756724247253647390) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 7969786155846221561878) (lf 1843421) (lf 1843421)) (lf 16577798361))) (node (node (node (lf 13356032135) (lf 3244301) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 963882476215304259) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098593321030) (lf 972862740790706184) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443547813) (lf 118760544075846) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3391821) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 16107503728) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 972874286937866288) (lf 14027432137) (lf 14027432137)) (lf 130307497500845)) (node (node (lf 48932092846103) (lf 10940039198) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 140746616209416) (lf 53332287332425) (lf 53332287332425)) (lf 8892402629997261095088)) (node (node (lf 1400995) (lf 878307490923020316) (lf 1400995) (lf 1400995)) (node (lf 1548445) (lf 9371909846634584522782) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 96768029491236) (lf 1843423) (lf 1843423)) (lf 1153056760108089528)))) (node (node (node (node (lf 1597573) (lf 1153061708849987774) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 1080950779504255006) (lf 30239724199943) (lf 30239724199943)) (node (lf 9371810785588483047582) (lf 918844286421270600) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 9076590809066900946982) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900812294652502150) (lf 3326247) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125901) (lf 109961363914776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 738675560569667598) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 135255500439656) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 3473755) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308936883) (lf 123156980039726) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623764) (lf 17181139072) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114718439)) (node (node (lf 119309428007049) (lf 13691543628) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639145) (lf 8855301930079440338968) (lf 12416639145) (lf 12416639145)) (node (lf 778333) (lf 140747018862606) (lf 778333) (lf 778333)) (lf 2007253))) (node (node (node (lf 2483200005) (lf 141304358904001) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 810743594935025710) (lf 101716168335525) (lf 101716168335525)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 942187) (lf 108863462883376) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3424565) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810471) (lf 116558702215196) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 1044920335634071572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 9445831958406169002064) (lf 16175145161) (lf 16175145161))) (node (node (lf 87421443301523) (lf 3244399) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 117659958689846) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 1108016360619688046) (lf 65426781003847) (lf 65426781003847)) (lf 70926084186161)) (node (node (lf 103914386137229) (lf 17046683715) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 6715425576528734748700) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 135249863294996) (lf 1728667) (lf 1728667)) (lf 17114783927))) (node (node (node (lf 2617434119) (lf 3260675) (lf 2617434119) (lf 2617434119)) (node (lf 128104984289417) (lf 918841539252813888) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466154191170060422) (lf 8855355995265201438784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 108863999754296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3350935) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 131951999451166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1062939682415673380) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 132507057873069)) (node (node (lf 7896026205551489900690) (lf 3383707) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 139651399532616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 9445525674049088651272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303419347177)) (node (node (lf 6509813789) (lf 1080971123154092056) (lf 6509813789) (lf 6509813789)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 7674674279463350894614) (lf 14832803997) (lf 14832803997)) (lf 17248985305))) (node (node (node (lf 9740205143286557491204) (lf 3277079) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 698140415009931276) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 134153707094086) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3539277) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 100067101294636) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 891813891691561016) (lf 16174948553) (lf 16174948553)) (lf 69826572574767)) (node (node (lf 31337759285257) (lf 1376323) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 6420169582758764707864) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 96766418878476) (lf 14564384981) (lf 14564384981)) (lf 16577896691)) (node (node (lf 10773348927599370608674) (lf 954848888547205148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 864785697729937452) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 114360215797796) (lf 17114587351) (lf 17114587351)) (lf 16443613405)))) (node (node (node (node (lf 1597575) (lf 70927023743073) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 109964250382408) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575993) (lf 1080973873006903368) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 114360350015526) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476770955) (lf 3457325) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 123155503644696) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802504266) (lf 891797947900542990) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13282160193960349040712) (lf 140753327095916) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822230220957885309074) (lf 3408225) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 1071965573368102982) (lf 121510599237781) (lf 121510599237781)) (lf 9372026984762366017710)) (node (node (lf 972878684850667656) (lf 14227767363) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526453) (lf 6715326497336932417564) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 6789077440436839301140) (lf 778315) (lf 778315)) (lf 16443416757))) (node (node (node (lf 10000375941) (lf 2105537) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 900815587818102830) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 8855355985369596788782) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 129754184122416) (lf 1876163) (lf 1876163))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 139648446742556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415695) (lf 10403102742) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 9076870059731589120088) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 109964048269376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 5534689829625983565832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 70926083956785)) (node (node (lf 990895282651873428) (lf 711652308504789016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9445705824631253565460) (lf 6510321749) (lf 6510321749)) (lf 9372058511608756486326))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 963877535526600768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453641) (lf 96767426125872) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 129754720993336) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 3547567) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622125) (lf 12080971828) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065127054) (lf 11141341222) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16175177957)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 131955086458956) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9076626821371245559816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303419347121)) (node (node (lf 4362313753) (lf 878288799225069596) (lf 4362313753) (lf 4362313753)) (node (lf 12953559213) (lf 7896071241543333707806) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 127553416003606) (lf 1826911) (lf 1826911)) (lf 16443449529))) (node (node (node (lf 1188989885655097348) (lf 3490077) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 828747552983023628) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 127557308317776) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 116559775957036) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1153022670079524920) (lf 5839167571) (lf 5839167571)) (lf 140203907735787)) (node (node (lf 5972893705) (lf 11678277678) (lf 5972893705) (lf 5972893705)) (node (lf 35737953542169) (lf 6420178589958019465240) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 118756651761676) (lf 14564384969) (lf 14564384969)) (lf 16577880243)) (node (node (lf 95119098552453) (lf 1008913529384468508) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 1008901985317683246) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 130852890460196) (lf 17114587295) (lf 17114587295)) (lf 140753327849660))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634747966) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 864777994370547742) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 1080962877890625588) (lf 17114341567) (lf 17114341567)) (node (lf 70925010280529) (lf 8707836070477622345764) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 110511187370117) (lf 3260709) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421184014633310388236) (lf 86871619387416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044953874296258696) (lf 1044920335097200652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577798375) (lf 140751448047696) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 3408215) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080969475564880044) (lf 98967723868206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (lf 132507192058031)) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974313) (lf 900812294651969560) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564368585) (lf 9002983962463372509196) (lf 14564368585) (lf 14564368585)) (lf 1675403390463148084))) (node (node (node (lf 1597587) (lf 17249067249) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 783720897659125804) (lf 127004935774343) (lf 127004935774343)) (node (lf 869299194305118384) (lf 6641611587432091074604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214430691536) (lf 140748629475366) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957888523) (lf 3457327) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 94568469331996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285802504204) (lf 1098963530759962638) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621357445551784008) (lf 9076770970644182138950) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 47830836387863) (lf 3211625) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109332) (lf 1153035864219058256) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 62129856913489)) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 12953526441) (lf 8855148809891132719132) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 7674674278363839266836) (lf 1810643) (lf 1810643)) (lf 13798732086116386390070))) (node (node (node (lf 1006706695) (lf 17248952513) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 864791188510081078) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430052551) (lf 9371810779537410097204) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 9445624775231123537968) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 3211577) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 100066161770526) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988943) (lf 1071941933532561430) (lf 14966988943) (lf 14966988943)) (lf 16040943787)) (node (node (lf 100615985488019) (lf 3277175) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 131954281152576) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 82472499068936) (lf 119311441649815) (lf 119311441649815)) (lf 132507192107217)) (node (node (lf 855771350710796430) (lf 900803493190197272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 7084360459103108497438) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 91269531746326) (lf 6241755165) (lf 6241755165)) (lf 17249001705))) (node (node (node (lf 13355835527) (lf 3293449) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 1080973874818842696) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 9127026696) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 8560262128882793775160) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660497452) (lf 14228455508) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192781) (lf 1071947981182058534) (lf 62128917192781) (lf 62128917192781)) (lf 132507057627309)) (node (node (lf 3825410071) (lf 10940022812) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 129751499767816) (lf 53332287348809) (lf 53332287348809)) (lf 141303419117745)) (node (node (lf 319523) (lf 819740898585133084) (lf 319523) (lf 319523)) (node (lf 1548469) (lf 8855355976573503766558) (lf 1548469) (lf 1548469)) (node (lf 6376054815) (lf 8560262110191096102934) (lf 6376054815) (lf 6376054815)) (lf 1153056760913526968)))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 954849988058832926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 1144014372185554998) (lf 12819226783) (lf 12819226783)) (node (lf 106390194929471084095537232) (lf 9445705833427346587684) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900803497552822404) (lf 3227943) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 98966247473176) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 1107970729880502284) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 134154915053656) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 3359067) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 112161863598126) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711230546) (lf 16375832692) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17114718443)) (node (node (lf 101715094446217) (lf 13423108168) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 7822230218754297856024) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 108861181181966) (lf 15101272217) (lf 15101272217)) (lf 16443662517))) (node (node (node (lf 1409359877) (lf 17249067233) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 918828892922937388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231119024) (lf 8855301941074556616748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942183) (lf 101166881374256) (lf 942183) (lf 942183))) (node (node (lf 9887797121270128132100) (lf 3309873) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 738675560972320788) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 8781623070961850581072) (lf 16175145189) (lf 16175145189))) (node (node (lf 84022336846697872777953286) (lf 3342697) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 1153040262265569368) (lf 65426915254343) (lf 65426915254343)) (lf 70926084186217)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 8855211860285916020764) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 114359142055956) (lf 1827019) (lf 1827019)) (lf 16577880247))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 1144014369366499382) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 8265042170506912530496) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 9076770958549554233392) (lf 1990851) (lf 1990851))) (node (node (lf 1215997189164187654) (lf 3473723) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7010555477762724118670) (lf 116558836432926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 891802896575283236) (lf 14966907023) (lf 14966907023)) (lf 13429734148749317144620)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633258023) (lf 117661166649416) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 91268592222216) (lf 135804653068487) (lf 135804653068487)) (lf 132507192074417)) (node (node (lf 8191210140077751713934) (lf 963853888912908312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 7084369466302363254814) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 9076590800270807924758) (lf 15101304989) (lf 15101304989)) (lf 16577798329))) (node (node (node (lf 7305658333200028598407) (lf 3162383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 1080976073842098252) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 1071941932593037320) (lf 119311039013063) (lf 119311039013063)) (node (lf 1099008067021611172) (lf 127556637229126) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7748434236364146507923) (lf 3440973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 17047027838) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 1044931880975925296) (lf 15101206733) (lf 15101206733)) (lf 15906480301)) (node (node (lf 1677893641) (lf 10603749406) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651925142) (lf 139653010145376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 9445624753240890982408) (lf 53332287332377) (lf 53332287332377)) (lf 9445818464106941382832)) (node (node (lf 1466531) (lf 900805692213452828) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9445525689442251440164) (lf 17114603743) (lf 17114603743)) (lf 1153055660596461752)))) (node (node (node (node (lf 1138823) (lf 1153061708313116862) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 1080971123556745246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 954873083440300104) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 101166210285606) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 900812294652502148) (lf 3375405) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577765) (lf 112160387203096) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 747682759824424974) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 140753058660456) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 936857584546742342) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140203773452463)) (node (node (lf 828746454143238280) (lf 13690830915) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 9371810764144247308312) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 8560262105793049591822) (lf 761939) (lf 761939)) (lf 2007221))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 819750794189783086) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 7527136368864564609070) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 114361021104176) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3473717) (lf 95118293049477) (lf 95118293049477)) (node (lf 34637770711055) (lf 117658213859356) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 1071941933398343700) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145129) (lf 8781695132953935151192) (lf 16175145129) (lf 16175145129))) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 123157516910646) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1153052356893474926) (lf 65426780905495) (lf 65426780905495)) (lf 62129722499121)) (node (node (lf 121506572181645) (lf 17047249022) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 7822230220953321111580) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 140747421515796) (lf 1663131) (lf 1663131)) (lf 16577781975))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 954868679756505152) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 114361557975096) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3375425) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 139648580960286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 1071946881670430756) (lf 999913480043151502) (lf 999913480043151502)) (lf 15906726093)) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 116561923440716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 101164197019656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 132507057856721)) (node (node (lf 4362330137) (lf 1143997876692082712) (lf 4362330137) (lf 4362330137)) (node (lf 4094074909) (lf 7379562407478526738462) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 108861718052886) (lf 1810637) (lf 1810637)) (lf 17248985273))) (node (node (node (lf 1188989884648439812) (lf 3375389) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 738675560435449868) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 135253218738246) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 3244369) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 105564659515436) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079633) (lf 972878684984377400) (lf 16175079633) (lf 16175079633)) (lf 13503584177088541573222)) (node (node (lf 48929945329673) (lf 1597608) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 7084252369413516525592) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 9445525676248111906828) (lf 119311441764505) (lf 119311441764505)) (lf 16443662547)) (node (node (lf 10773348923200854310916) (lf 954870333855924252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 900814494748966956) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 118758262374436) (lf 14967038111) (lf 14967038111)) (lf 140753864851676)))) (node (node (node (node (lf 1204363) (lf 70927023743041) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 116561320149076) (lf 96218610196615) (lf 96218610196615)) (node (lf 8657575985) (lf 1080976072030158924) (lf 8657575985) (lf 8657575985)) (node (lf 1013431976714764496) (lf 118758396592166) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3506477) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 131951596797976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458444) (lf 936833944174329870) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621357445551800420) (lf 134156391448686) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7822230218758660702340) (lf 3473761) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 972891879123910736) (lf 134704738771093) (lf 134704738771093)) (lf 1974385)) (node (node (lf 972878684850651272) (lf 14228676692) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716973658265) (lf 7084261378811794538524) (lf 101716973658265) (lf 101716973658265)) (node (lf 778267) (lf 82473304375316) (lf 778267) (lf 778267)) (lf 16443547861))) (node (node (node (lf 11074117765) (lf 17248952545) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 918841538044854318) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 130853695766576) (lf 1876131) (lf 1876131))) (node (node (lf 774704907278172292) (lf 3424567) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 11275583518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966988999) (lf 891797948437413910) (lf 14966988999) (lf 14966988999)) (node (lf 16040960235) (lf 9445804941206451241048) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 112163071557696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 6789068426640514777096) (lf 119311441748167) (lf 119311441748167)) (lf 111225898279995991998988336)) (node (node (lf 990895282651873420) (lf 878288798956634136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 7527136358968959959068) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9445831925420820168724) (lf 6510321741) (lf 6510321741)) (lf 17249001717))) (node (node (node (lf 11208302727) (lf 3178761) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1008913531800387648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 698134917183275016) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 130854232637496) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3162439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688749) (lf 12215189558) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 891803996086911014) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507057823949)) (node (node (lf 1677910037) (lf 3539327) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (lf 132507057660081)) (node (node (lf 6509797401) (lf 774704902311346204) (lf 6509797401) (lf 6509797401)) (node (lf 12953559197) (lf 8855301933377975222302) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 129752439291926) (lf 6510338135) (lf 6510338135)) (lf 17248887001))) (node (node (node (lf 92919001325703) (lf 3522845) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 1008923977362178134) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 10403020812) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 129756331606096) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 3473749) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 117659287601196) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 13288128539) (lf 14430150867) (lf 14430150867)) (lf 16175194347)) (node (node (lf 5973155865) (lf 11677491246) (lf 5973155865) (lf 5973155865)) (node (lf 1405158271937331252) (lf 6641539518842936737816) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441666201) (lf 135249326424076) (lf 119311441666201) (lf 119311441666201)) (lf 16309182643)) (node (node (lf 125905692598437) (lf 1080949679992627228) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 864790095776448564) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 135250937036836) (lf 1843297) (lf 1843297)) (lf 134156258083004))))) (node (node (node (node (node (lf 90119) (lf 115457138711704186634616894) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 878307491057238046) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1144013272673927220) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 8781623046772594769956) (lf 6510288977) (lf 6510288977))) (node (node (lf 110512261111941) (lf 3309861) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238059478307651596) (lf 11275534360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769480) (lf 1062934733606715404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 127557845188696) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 100067235512366) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8929188018558074372242) (lf 15570526312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114734831)) (node (node (lf 101715094462601) (lf 12886237248) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 954855490180513816) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 9445705820233207054348) (lf 119311307448473) (lf 119311307448473)) (lf 1675403389523623988))) (node (node (node (lf 7158066364012550996100) (lf 17249067233) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 878297596391964716) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 6715398563727063498796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843877) (lf 8560262118987189125158) (lf 843877) (lf 843877))) (node (node (lf 42333143932939) (lf 3178801) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1107970730014720014) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 9445705852119044259910) (lf 16175145191) (lf 16175145191))) (node (node (lf 47832447000599) (lf 3228009) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 131953475846196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1044953871208480856) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 62129856913457)) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 9076626827968315326484) (lf 1810635) (lf 1810635)) (lf 13798700558169410289718))) (node (node (node (lf 1543577607) (lf 17248821441) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289445) (lf 878307492667850806) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 8855337974269622157364) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 7969930285327948841008) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707908) (lf 3277113) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403519221903) (lf 105563719991326) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 1153003976569085974) (lf 16040730767) (lf 16040730767)) (lf 1071986469458493610)) (node (node (lf 118208171532435) (lf 3342711) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 139650862661696) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 7674521149379438624776) (lf 135804116164807) (lf 135804116164807)) (lf 132507192107185)) (node (node (lf 999886538786652302) (lf 918817891968114712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 7527082316872943042590) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 6789194535126662774806) (lf 15101305045) (lf 15101305045)) (lf 17249001689))) (node (node (node (lf 11208417415) (lf 3326217) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1144024264971190339) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 10402988040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8781623057767711047736) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3375433) (lf 14161191059) (lf 14161191059)) (node (lf 1369155863667154990) (lf 14362673238) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192777) (lf 11812429872) (lf 62128917192777) (lf 62128917192777)) (lf 15906676941)) (node (node (lf 31337759301641) (lf 10469531676) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 131955757547606) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 134149546344456) (lf 53332287348761) (lf 53332287348761)) (lf 9445818464107210014928)) (node (node (lf 1351843) (lf 878301993364799516) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 8855392005370522796062) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9002983967960930648086) (lf 8523603999) (lf 8523603999)) (lf 1153056760913395896)))) (node (node (node (node (lf 1204357) (lf 1153061708850118878) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 963857187447791646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 900825489865244736) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 6789194543922755797030) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 900812293645844612) (lf 3260711) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577771) (lf 100065759117336) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1153006726154289164) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 135254426697816) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 3391835) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 116559910174766) (lf 12282405043) (lf 12282405043)) (node (lf 12544200349672429731860) (lf 16510050422) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140203773485231)) (node (node (lf 119307280490633) (lf 13422362691) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 7379562404179991855128) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 118756785979406) (lf 14564270233) (lf 14564270233)) (lf 16443662549))) (node (node (node (lf 2483101701) (lf 17249067201) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620096901296) (lf 7084360467899201519662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843843) (lf 7969822198936891752496) (lf 843843) (lf 843843))) (node (node (lf 95118293049483) (lf 3375413) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472298815690) (lf 747682760227078164) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638241481) (lf 9076770976141740277840) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1071984265065775208) (lf 48934106488855) (lf 48934106488855)) (lf 62129722695729)) (node (node (lf 1946329101) (lf 16107724912) (lf 1946329101) (lf 1946329101)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 118757188632596) (lf 1826971) (lf 1826971)) (lf 17114783975))) (node (node (node (lf 2617368583) (lf 3195139) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222793) (lf 900827140743299136) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430036103) (lf 7822338327135587500096) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 9445705840024416354352) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3506491) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 117658348077086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 972867689868099620) (lf 16040648847) (lf 16040648847)) (lf 16175177963)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 123158724870216) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 9445480638052814864392) (lf 135804116066455) (lf 135804116066455)) (lf 141303419363537)) (node (node (lf 2080612377) (lf 1008913529116033048) (lf 2080612377) (lf 2080612377)) (node (lf 4362575917) (lf 7527091324072197799966) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 101165136543766) (lf 14832804045) (lf 14832804045)) (lf 16577667257))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 1144026463994478659) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 698136016963354636) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 129755660517446) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3457357) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 95669054717996) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 1153018270220419099) (lf 16174948557) (lf 16174948557)) (lf 8855504637150434525356)) (node (node (lf 3825410069) (lf 13087522846) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 9445795890026731372552) (lf 48933972287513) (lf 48933972287513)) (lf 9445818463007429755056)) (node (node (lf 1351717) (lf 918820090991370268) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 783720904437121068) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 7969822192339821985828) (lf 15101321375) (lf 15101321375)) (lf 1040507)))) (node (node (node (node (lf 1204359) (lf 1148553160883421374) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1144001175226966046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 963880282695057480) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 7969822193439333613606) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 116558433779736) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 828747553117241358) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 134156257230956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 139649654702126) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262711230484) (lf 972886381565771846) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16040911023)) (node (node (lf 972861642219094152) (lf 13691805772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703145) (lf 9372026936926361485336) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 9076770939857856561166) (lf 761931) (lf 761931)) (lf 16443547861))) (node (node (node (lf 10000343173) (lf 2105585) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 878307492130979886) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 118759067680816) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3506485) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 747682760361295894) (lf 14027415751) (lf 14027415751)) (node (lf 15638012073) (lf 9445777919608686968920) (lf 15638012073) (lf 15638012073))) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 131953610063926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 76974940848136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 70926084153393)) (node (node (lf 846763051944411276) (lf 702645109250031640) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 7896017197248293535772) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 8560262109091584475156) (lf 999920077649821850) (lf 999920077649821850)) (lf 16577781943))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 954870336271843392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852103) (lf 9371909865326282195008) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 118759604551736) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3408193) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 11544100908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 1153011674963247140) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 15906726061)) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 117661435084876) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 7305739390291907379208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 132507057856689)) (node (node (lf 6509813785) (lf 1144021517937393688) (lf 6509813785) (lf 6509813785)) (node (lf 4094009373) (lf 7527136360068471586846) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 114359276273686) (lf 14832738461) (lf 14832738461)) (lf 16443580633))) (node (node (node (lf 9740205143286557491204) (lf 3391773) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 1080980471888609364) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 747682759690207244) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 140750776959046) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 109962706092076) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898653896) (lf 1071957876786708536) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 110621361578709332567834670)) (node (node (lf 48932092846101) (lf 11544059948) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 7379400274593406222360) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 101164465455116) (lf 15101272279) (lf 15101272279)) (lf 16443662515)) (node (node (lf 10773348927598900822020) (lf 963856087936163868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 918828893258481708) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 127554355527716) (lf 2089183) (lf 2089183)) (lf 140753864851644)))) (node (node (node (node (lf 1335435) (lf 70927023611969) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 117660831776854) (lf 127005338443943) (lf 127005338443943)) (node (lf 96718788228421268288241712) (lf 963886879764824148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942040) (lf 129753513033766) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476787339) (lf 3522861) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 972862741193359374) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282160193960349040712) (lf 140753461313646) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 112162266251316) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854716114) (lf 1044949473161969744) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 62129856946281)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 7379409283991684235292) (lf 12416622761) (lf 12416622761)) (node (lf 680011) (lf 7674521155976508391444) (lf 680011) (lf 680011)) (lf 16443416757))) (node (node (node (lf 11074183301) (lf 17248952513) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 954870335466537012) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 7527136372163099492404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 134152230699056) (lf 1925351) (lf 1925351))) (node (node (lf 918820095354028164) (lf 3506487) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524510375) (lf 94568603549726) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 936833944711200790) (lf 16040730823) (lf 16040730823)) (node (lf 15906726091) (lf 9445831962804215513176) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615582834823) (lf 3277173) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 116561118134336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 81372987424776) (lf 119311441748119) (lf 119311441748119)) (lf 111225898279994892218925104)) (node (node (lf 8117414155484147122316) (lf 783709902542848024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 8855301932278463594524) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 7969732112650693017622) (lf 6510321693) (lf 6510321693)) (lf 16577896681))) (node (node (node (lf 13355786375) (lf 3211529) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 1080971125838446656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964745) (lf 698139315229851656) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 135252279214136) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 12886278208) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 10939990040) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 123159530176596) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 114358336749576) (lf 53332287348821) (lf 53332287348821)) (lf 141303419314385)) (node (node (lf 6510092317) (lf 878296495806578716) (lf 6510092317) (lf 6510092317)) (node (lf 1581245) (lf 9371810767442782191646) (lf 1581245) (lf 1581245)) (node (lf 8523620447) (lf 130851950936086) (lf 8523620447) (lf 8523620447)) (lf 17248886969))) (node (node (node (lf 110511187370119) (lf 3178789) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 1144031961552699459) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874766045382) (lf 891797947766325260) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798631) (lf 130855843250256) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544936) (lf 123156845821996) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309199059) (lf 13288824902) (lf 16309199059) (lf 16309199059)) (lf 132507192090799)) (node (node (lf 48932092846089) (lf 13087653934) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405154423445291032) (lf 7084261376612771282968) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564384921) (lf 140746884644876) (lf 14564384921) (lf 14564384921)) (lf 1108019665060905138)) (node (node (lf 99517145063557) (lf 1144000075715338268) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 954862088324022324) (lf 12953575607) (lf 12953575607)) (node (lf 6510338137) (lf 140748495257636) (lf 6510338137) (lf 6510338137)) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p27431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x402624684d89f1f07947c746f590021bd20e4c1c91f593f2e343843708e63f2a803c6430c8a009a7f0c431069e3f5c7f58fe111c5151e2a385b69e7310dc34284731e71401633c86f8a00719e421f428f85820a3c04f8270a0031ea43294fff80963f924a3c8d3128d3ff60f4822e9ff73fc43294ff9800a04c27fbc01d01893e3e33f8f8e80f71af4377407980f2000403d435d86ba08ba797c1831e5d3fd63408f7a9fe709bc1e54ff189261b1a7f7c1b3023d3fb633e8f7a9fd7079434082189fd310641734f8383ca059c1a38f8300f13f9e15582169fcb10c433e852d0881064e0c98fe3849e024a496c4110bf6165a439c7710f4d0a5e4968892851b0a5c14683ca825b07940b28347025a21cc10c4fe1922e22427edc8e31fb61a6a7efc5ad095d3f76323871a9fb7245c4954559855a085a2abc5570b5615627ecc57509fa15527e2c34f1f8924b6469892d0d393f5e33e853508813f5648b886486e31a4402f845286df0dbc1df83709fa700d47d44f5d83c63d727e2c1e51f893f460f282ab042e032c7e7c88d10df250c4374fcd8c9a19047e5c54508a53f26007800b029d3f1e00581509f8b19d4029821890e7223c1a0c93510e50cf61a083b906793c260358f089f8704f42fa85549f8313d47dfc5eb0c413c462fb8707101d055e2078f1082a7055c00b81529e771ecc79d4fbd891a135244dc93d1135227e46d889e8d4319cc3504fbb84ca0af27dcc6bd0e35072e1de83b70bde072a7dbc0d1004d08c6204840d04613ed620383688c9f193c0134fb38c6a18dc38d4fb1908e188a76ac2bd0fde3b527d3c8d31259225e7d3889683eb078c018827f03e93ebe071811c9f5b026406e4fab8be216da7d4c09901813e9e4a789549de3069c77885b69f4b07a434982309f47168c2d384d29f430e9404a41c98bf207227cfc3bb0782189617b842a8c4718942d186229f3b2574468c3b511b623427cdc35312ae22f64a488bc9e2710347894b8d8a162e320dec1a503793e661d284249f2f17bc30e4f958356069405f4f9383d609a40134f91901a1c6a7bdc04b1ef53e3e1a4821891bb1004212484d90ba213446e843e9f1b00643294f8b8d0210fe218843e9f1316bc26a493f926a24fa7a4c1891e913e1e1de83c905393e160f4868f0ca53e0e10c8f819db2217229fc0eb0a7e141a7aac0591ea93dfe03a88819102253442f48ab928622aa7bec69f042e3b6449148a79296229a7bdc431087e3de603a8f7791ba252c42e4f759546074c55e4f7384ce0b327b8c05909a923ee4a488fa9edf1c6406e84d49edb2d1455c81d115a53dae1f8841e9ed3252c46e4bbb8b5216d42584b9f83c607d25bbcbbb173e07545bb4f6780b602327b2c1af1545366e0b6816302f2366a7b1ca8503a22a42655c05900be1352630ca99151e04ac5424c5f995631840ae8c5e995705b40b18caa9ec312342584f5f8bd618723bac7750b6d3d7618f865b006607da7adc1e500a60d1c10b8f5986fe3d5e444894b11853d56133809f01b9031e2fd84111029030e061800d018d3b762048edc9ea7173c2584f4d905e204a3c7c79d0f1e194a2cbc1a7039112962f68f4c893f127c2cb84a49ea316ec2b5860c9e9f17443c987fc9e9b20d47a5c405102910be2ea87fa885b124c2fb870d102a0f0436341218ff21fec3b986670ca5046e08d800f0241025621783b70859024e04a800b01253d2602d809290a314142608552909f0024428884e894f027425380c09e8f1ea440985ab0efd3d1676689189dff0bb477f4f43881e205a7a0c665046e1ae279fc7270cde1a8a79ec65b03e93c8e21b8f229e77102c4084f398a86114a79bc31707953cd621b846f0d0e114a799c30f06d53cc679288c49e5f038c0aa48c7926a231a796c5cf0b6d3cae4918931929624c2794c4b7097a15242db4f27994616da792c94d11013c8e2a2846d08a50b0e07283ca814306ac05042bf85860afc1e54f218b92123427684b09e3f130425f82d29e3b08c43478693102d3c6e349822e9e3307a41184ec78b9a3b1a78bc3e70375040e0898103004d3c5607f810d004d06ee2e981ba9e2717e40d380db03953c462fb871910293c3e0f48695046121ae4a1886a9e1b0f7c2154f0b8b1e3b0a783c1a51e0d3c2634a822e9207254c4814909929e225a483c9211211215642a8906917f242449088be92a306944a84f0787ba06f2782c2f1084d3c0e2ea84b49d93175c76449518bb22542780c3a50d6e1faa4a8c3eb037924e61788efc8e7b24e439e493b84ce0b3a49cc95112a624e242bc85712753bfe1ed84249dfb0e8c2124ecb87323b2a77dc3c505ad3be605b81bc9def07ac0f683ca9deb099c1514ee79dce2d42779c3e90dda1ff276fc3ef1dbd21de4a788769de303ac0e448b1929e22c2777c439087616da776c4fb0a213bae27d853a9dd30c3c13383e107953b9e1708af69dcb0f8c0838ec49dc72a4c0ed8aae9dc306f40dc83e302393b7e18683529dbb069c09d81c89db721fc76cc94b111123664ae841f10b7216c46c4ed59daa202276bc07d027e066a76ac959114b24f445248a192a62282769c0e3004d3b460d381ca9d9f13f42914ecd92a625421cbc3971d970f642124ec9834a02ec763c3e70379216642c887a8377069408481ba9d8b06940dd4ec381120672760c49309a5) (q (ReplayFast.packedGroup 6 0x19bc39390970061431e015804500e943161198f08a187219c03a45418a8214f42db50c192563f5403c50bf898a16da82ec66f20b9233e13c82e4899b08dc46744c9899213322acc67b0ab142f61258665065e083285dc67b126942e6190865f03ed42de33c90b580563dea247c48f0d8d42ce187836c9e633cc41bf50b181c6165a432c865112142be03a8f81042d42b633c8f7a9eef1d8c18448f58d2a08b2039c02b008a400c7bb807289d323d42744f6783123d9a855c04f214d00c60188279173d42a602983470431429e04b90588b4323ec2d050a58cd60832851c41906f9428620b8382a0df41bc047509f8b46155284ec05b030e024284dc24d0072017446750998cca082a84bcf25124a1a7a84ac92b0d453eae27e8faaa1270c7c7ae8f310705424602782ab0cea0b9a847c52f1699233e34486651ffa08b410688cf041542365a68a93024a2b22845ca8b1522422616d8a88a10f3e7440250858ec61ae2841c5f10aa1420602f8477011d41fe2fc8596a0fb147408e507b820e0f8c2558ec49e7b22ec1a94dc18b46134a6dfc2cb0d1e3c6228dc2cb1e7914666df852f1b81110628d851880ab015422050798f12194a34dc7390d3541de1c684248cfb025c33e88e085270a4c836c6c120d921be0289003055e21ba83ac26f0ca53f6e2d585b109b110fe7ed843ea0e716bc2da84d4a0e30abc37c506f8b1e022a836c09b04e141ae201842aa0d3175c82a50678b961fd2832c35902a90cb6029832ca0c70ccc28f5061880210a282fc5c70a41417621f87251fb5416e2fd8ed0a0b30aac81d505783a607645578b3b20ab0f747625053880607126e0c5351c1536fe6df852d1b81414620481c4a09f0c44076504d84860174047504b88320b9a352c39506dd1a8e35286270d4541262f781c6a08f017c4a9449189220282822cccd0b6d410e2fc81c6a083003c81fc05b1df140b6027902ca07b19d410b50338d1a114a449c8931f1540ae0718ef8a0471ac43e587d70efe194a80ac5ab0b6213527f0c5ef1da13f5e2e681b89fa30144472cf8b0d020aac449c8e51126085a79ec68f04593b7e76f8df49e3b17ac7de4f1b8bf210447684ef982a2055420485f91da13b8634a84529dbf115c6f849538d0e114a11cceef206508be11c822e825b19d4096494f809e3f424a6c1a51dc1252e33a8f1a9293195c81549478092408a4a2c1e91e391a8622e86a092870114816493d8692251a497c049125d24d60248fe69243015c7f0491f88623f5a48bc0572029078e0f18f3c922b175c77c41f383c607ca0f8c1e303e107de0f181f6836306840d848db86ea3b7a10ac1e50429085e0f28216900b1fbc402480b8fde202a403c7ef100d200e3f78802888710c422148098fde2022460c8db118121f646d887c919b248446649139242247a47fc92111fd23c649088f091c7245c47148ef927a23ba459c9491165232e4a788ca90a7253c42948eb929e23aa486c953121922e64a988b8922324d44a248f5928623d2434c94d10d1212e4a5884a8b4324442d0490f92261682486c90d0b41233648a85a09197243c2d043b5919a0ed2429c8cb0769002642980089097212c004500b834a402a801c05120053e5e2e68f969f9b01a47e64feb80ae3faa7ffc45f1ffd08c60f4823083eb19740fa453f887614fa7c5c0571f153bfe2008efe9e4701a47914f418d123d02763c1a51d8d03b60d480ec84e307ac138422d83d208b2115c1e9045506de0d281b6837306940dc41bf834a06fa107c1e7041d08360f3820c8413079c104420b83ce082a229c43708a50c660f683188a0f10ec28341c7834e071a0e6c1a7039907160d381c486cf019c1b34f438bee3d0a2a7c6910a9d0a3e0f5828e9e1f01ac7874ef38baa3bca81dc1e51f9e085a81cc0270c8608b2774c133004d0a9611d808e85430a841dd82a48c5318a434e40cd812e0332469c01d01790dc623a84370a860dc2467c4071dd121ee43d83b51242233a449c8d311253df624684b29e37079415687271ef90d9e0f483671e3540de2d8855a857f17e424684d2845f07a4117822d06ae0afa1aec1e906b940d648d88f9929e23e2220c431088140ce3ba85b701d6141a818c5f70b6d08660f28218865b079433a832c851f1b041474f0983d23c2203bc02d02ea01da817c0d3004d110629784408ab307942ac4f0986b63c22816c6751fcd3e9e04e85b68d431964350435d8d260d72432c91710ca01d2433c8671f4e1a7a7a1c7191e8540ae397869ea03f063480f454d9f0201c22a3c54d0a8d3f2e0348fca8a3314642db44cd899a16da2a7c43700d2153c229502984a61d8435c502783020232812cf570701251e0248946925f05cc191902289b7253449744d789ae16b426d502386923d647c7486d929621b2499c9431265408644482e4a03b1a0402b81e5055a4072173c1e505cd407e01b8090a03b1aec10b901b8df224de44988d3126d40662f686209193254c46483b49fcf07947f350178cc21af43a086eea02b0d1c7f55013831e4032808c6b70119403e0f48f08a01b00dc0464fcf9f9e03324a3c67f1f1e1dc43d38947112514a63dc836e8a4b14942d2852891c310fc437c0cd10de2382805c5d30371229e2d885ad0aa10b9e10b82e71113229c4444871929621c2196c34704310ca619683290795) (ReplayFast.packedGroup 6 0x48160a3814b004d480e2ef87ef034216fc4654335866a478a900c26d05a547fe21c84aea3fb1b6c3678652a3f710242fa814d0b2d315e2ee85df18ad47e6204813b038947de2fa813d038d0eb62fa813d0b2d0a2e2d885ad0aa90a1614583ad050947d62ba91d2a06f17c481b84dca3e72ab40e98ac680f71d1403d51ed9d0a35ac2338e949703174c41c879323e12c7658e91ed17012c7658e8b3aa3e30fac3fc51ef89f6158c28851ed963a2b248b38b3b03b22d3a8c2c5d9230947262ec91c8a3d71ecc20585f7102547a60cd87c706dd041e083833ca3af0f3c16d91d6a3cf17641f588370ff147962ec83eb106e1fea8f1c66b041d47862ec8ee4a3bf0e441108256a3bb17c422784dc85ab1ec42f9881285a30b541e082d0a3b717c409b857f0aa9402e084900aa3b31ec478851d784ca0a1a8eac6e1095d473610d836e8e131c248e651d3821214828e8c8390ff5473e0a0819aa39b103c40a51cb8b9617b44138620a3930fac762517b8b9645ea5bbc8311f812cb62e58fc0963b2cb458e8b7715c147061d1919496ef0e8c8ca8b5081db14140764b1d965a2b245bb91c11639469e04a915388020c0a82bc3a716a720ec2144b1da2a60f7457b85d9163a20ec8d34b1da2a62d3c2ec9057020e2c744a880a307ba472444a8ecd15c20e8c49c91b116162d4c40d91b6a3930f4c8c68b0b15c224e62008938a2ab20d41ef85cb22aa1fe28e3c3df108243d28e2c8472229470e1d39198a38344fc59651bf87be1fea893c5cb07be449a8dec8410b96187a8ddc2dd04ca1b2c0558286a373153c770836aa36f1bcc8dac3fd0bce20228d9c5ed0c3d46c62028829085146be24a80a0a35b139439e45418a8213727eec6411fb946ae13290e2a347039c8d0c7790a0d406616e9134969b20d480c4b2d9076468c1ee91a115922ddc88f8a9303ae2bdc5a88ae1169e2cb41d285cd21f244541fb80950852028c8d38b4d05b20bc41df84050bca2c2c5a982650de61e8c40589551212463414283d303de2c743ca8338a3530e6c21451a78d921fea8d1d1a3159146963d98812a3472a4c0e78aaea3432b248d081d7152546865a7884515922a4c0e78aaf233f17347e0519d905e055a250c4a10b3618328cdc6f3100946661ee8428a32f227442c81b0a32b20fc17e8094a32719ac33487fca3230bc4215518f8f261fe28c6c26505ba0a1a8c2c3eb0ff522ce41c861e913317348bd43b1891a12ba1d7c3cf230a235c20f83b1075e0a1c19388b31131461648488b12309462e1f581baa313028c4a8518788a2135a8c2c28707660c9a8c1c83923031e543fc517f8cce01ea36fc2271f691b4e36f86d30ca545f61f98806a2f7210c7e051798b9a45de2c69175907244b28b9c3a7229d41de1ff907696ef2ddc564453b920e14ea8b8c83b07b645448a1516f87b620ec8a8515b87d2456a8b6c6f3101145ae110836896ef2ddc0ec8b4f16ee459c5c04b7796ee2cea8b4c3e91072172c3fc51678b1a459641c913ca2c7173489651618bda209c30f515b8b96456a30ec4f50c39457e38582cea2bb1404076515b907a44aa8acc3a70849455e4209142a2ab10142f684290f86204a897c5cd225d450620283db105245442154b7787b645045bb914f107645448a9cb4f03a62aba8a8c9510bb20a643fd514f907602528a6c1f906712dde1d38b76a2230f6c1769110a29713f42a95149889a194a8a3c2fb228b21148a1c3a7012945065bb913f908e163489ec5cb225944ee2e59114a27317a42bc861ea26f15e47af51358de61cf2899c50721dd44c62e68847225f1634896c5eb0c3d2dde5bb8a92971f17345c7512b8dc61fea894c8450855448e2028ec7905e10aa5bbc15b16ee075c0e781d5155e2d3c59d8ec722460a642e69127908e1fea39ec73d1011448e0e78aaf03ae2d3c0ad8b7703aa2cec2f59122a24b211c21551238b9a211c30f80950fb61fe25c7c8491f812e0656481d515252dde1ed83e716ee2e3c0ed81d117012e3e5c781cf17a9444e3f787a3061a444a88fc3ff223d44861ff83df223f0e3c214511d878a0a7a88dc3c1053d446608a8ec4a22f200468948cd919a256a87fc0ab21fd44562f485770c3d444e7ce880aa2231004215510f8b9a4152886c7a3100d442e1928288a213211c8805107861a232287fd10521fe127a882c3d30b8202ac881c0f9036144062c085c70c3d43fe4778878920f241c4ad4de58cd608226cacd950386379287ec21b059943ee3328208a1f3173478350f78b9a06f287ac3ff071a10a2879c6650072082a823c477208d3cc685c83211e6143c60228070a0fb038c0c2803b20f943be01d811f034a06d42db4ed380c23b4a876c681042d3dfe7bf8030a1d7039418c50e980c636fa1dac02f1efe435210cc675009240f410c830d07ea0af445283b48d3719d432d869aa1cf17b440950e58e961ae228dc0630a350ad632d802f0cea011442f885d1e4a3b640f181f7128640f410c830d07a60ac415a90e39192225414341f1863e07c2870c65f064a01c444081f6a17b00fc85e50df8bea3b4286ec23704191dde3bb8318a1b710641c150d990c6231c1bf4fef80763fba86bcb51088a2d9a86ac65b0061434e03a90959faa4252868c67308c200bc867c65b2185433613883ca8d8b1b1413850cb8b6e039c28350c98cb6))) (q (q (ReplayFast.packedGroup 6 0x6a40f38dbf086e009c01f83c90786130478f854310ba3b644388d0508da30e465180451286339434a8ee11e4614ac4434c398e4e30e41578c98910f328c65a8cc5128603840af8ce502620d0c78c4543805601e4863807502b6327c0238c2d192110fe79f849918ce3ffc63e435b9e7e339c633835b0e4e221c63a8c89005e12fc90a8c7e86b73cfc6738c670d4210fc862835b0a8634a4667443f990631d432d854318fe19cc025843e8a8712fc2a14f3f98fa1a640d38f3f20c7120c58e4f3f8b6a16a40d581a9110e12c4003866903ce339c6df8437004e3cfc35e86ef03f62bac39c8d009e7f1a846828ce718ce3cfc443cce718ce1a847ff835b1996221c6944dbf98ce31f483190c286b71a642da85af0b5216cc82283b52192012402280471a36337464d8cbd0a3636fc1ad8260a1a333fc862c94b1995430e01590c1a42a33fa831c6a120c63412694c3b52192011469484cf193d418e6738c6718fa221c8318cca814b0294425506399ce319c63e90631e7f10dc0d481ab03ce009c01f8d0b19623cfc015892b1faa01e4056815b212b30b465d50638e3a42540158079218e01d40ad8047185a418a443d0d5076a43244438045008e3f5403c815b185a3314831c4cf19213ffe01592149297012c8684543898211b467383c9077a0f0c1e382d315c22c2c90c86951e323b84791854306da08cc1c5829d16760b6c57b48e38b6a16bc269486f80ae252a351c09710dd1a866338ce718fa418c3518f3f0e721cdc6858d011a26238c42e8f6909323ffc3508d0f0f7a3432679c55d02b605fc0ba8cf1196200fc6795063805624944958f251faa435403c8075199605fc0b4804b009233c465d8cff218a336a803c6bd1f0933d64ba802699e706a40d285a90b6604648318116985b06a40d3854502a1193e0d481ab0c9a193a5fbcbbb0ddd277e0d481ab200d252627586b891c705ec03c486b8022004c33083c70b661d0435e90230d71219e1de85a90e6b1f5c3ee87f88dbb22444718442896706a41e183c7034e05440ac818b06d5001e0038ce684fb069c58e4007800e3422056c04702be01c2003c3bd07920a8c4ef800718ce31f413e81a5006e32c40d78aa4800f31f436e89df0052001c056849909661cd42638ca08e6b012c397865708c219cc86144b39a0e1cbc32b84610ce6219c8634499897e33fa198c467099e3462056c5b50b5212cc13e83bd07920a8c90b8af8800f0cc436e89df0b520ef43fe865d0062221c7ea888310d609f401483bd07920a8c1e18735015a001c04b8f7f00e225243a587d10fb21f5c213849908be05fc67984cf192d126667a84991a59252613e83bd07920a8c2da85a909662be2456c8ad1a2a119468b48ad88b6117c68e4735877a0f24151827d077a0f0c90b874b0fa21f642138d1319e21266399841918590cc64ef80290e6a0cc424c803f049622b46788cdb196205cc024807110ba3b647c787bf1a1d126603783bd0b52095c3ec87fc866309f436e83bd07920a8c2da85a9066222b43e88cd70e662fe43a584b31be612645fb48ad877a16a43fe433193be0ef41e482a30b5200fc33290fb115a33c419887fc915b09f41de83c3078e0dcc19d87d1084e344c454c41917e51cd613e83bd07920a8c56b823719951b764a489df0dba0a9c685873518f921a679288a88e6b1c8c13e82e511523c940fa8c670072332a36ec3c90786252416982a713be00a443486dd199619745cf888311560b9439787230e661cd46978c891a6a34842608d1b00963dfc22f87dd1a5121a61e483c312920b3c16989df007e0a9c01481a710d2342c3918c7d04fa0b944568fd500e232c40ad815f02e632ec6788cd386b63f22434c04b000e31f4685872304fa0b944548869015a33fc26092169293277c4a48d0b0dba334c63a865d0e4600a45cf88831156483c6438c6e99a7252468587230dba06ac0d38ccb03ea220c4558c8701ba3262643c2af05c925264a48d0a945b1a24116494993be0ef41e482a3129231f413e8ad692931c8c01f803918fa09f46338cb11292336c156867b00920b944448216929308cc11b8cf11a0e05cc3378a0121822522500c3c3078e1154230846708d233fc6808d051e1e3b8434a8f230a860db24efcce713be342413e8c7c93bf0ef41e482a3145a06ac0d481e7004e18ec1078a2f034a0f0c0d38a0113be0e5c0e88a28945b28b41de83c9054606a41e181ab19ce321c16781e9004e1b744bc4c878dba288c90785b5035216bc0d5921903d2009c21b84dc8dbb334c36e8c8699a709e413e8cd2a433486415782ab19c948662da85af0b5216cc64a82ad1e4d483e0d581a701b928b667383bd07920a8c1e1920f1a1228b41668c7d04fa288c536ccdb05563262517c1a9035628ba516cd09077a0f2415185b50b52131c25984c714da09f45164a6d898e320439a8a6d18ea09ec516d217145929b626381a90356069c0f38027242e29b438580dc945f082c0f3863b004d28b60d481ab145a28bc01352179a02126463e520f835206ac0f48027241e342290ac6731ef5484e0f192119e4a249434e520f98fa09f44bc4a23835206ac5138a23004d1b7613d8c7486630cc410446d18da21b74329520d8cce147a905c83707d617648f887fb0f1247f2361c6c30b6d48264a8803b2391481e0ef81e11505) (ReplayFast.packedGroup 6 0x5a41ca8a98977f11542d785b30aaa0f0c40b8d0b1a0a343c65d872b0a62435c5b48753222d181602a8605177e1f743948c66977f181402a8ce7077a0f0c2138c67078616bc40a8d0b0e523ce46788d131a1e10644008b468e5334142328d008c0b09f43598ce700aa319c13e84730b6a16a425883bd078630ac213860519e21ca40bc80788e53069443088ab185e3484692872908322efa617cc2f0e561cec69a4c2f90c222ac0d28bbf0832344a5dfcbbf18a602ac17446058b5216bc30d8c81191231ec6418c8f0e5610643028c58985701546808ce718ce09f423981ab035210dc0c881e9004e00a40038d0b19e230ac395807910be3c94617823715d530be66590b90fe23432615ccf102fe3412613c7b906d9233e2d785b304823c243e685548323064463347c18cc20f1c2d986bd0ca61f643e6877e86b701d47c08558832331f43e08687086e064422a80550b6a0f242d783c30b5206ac0d384b106b60b3c06e84d88a9b3404665872b119d0d9e024854d0ab10d6e0038661079206a41de81ab0d7a1d0437786b9053a07ec0f380268323339c02a87c10d0e001c33084370b6a0f241de85a9078e16cc25881910d7a1d04377829d03ce194c3c4877f0f8a1fe20c8ccdb0056012403a885d1db2156468540558466015468340738352069401f832f0322045a02acc6700aa0d6c2da85af00e61a1c26e407380aa0f241ad83bd00e60a7400387550cc20d9c6124bb198ee339466e86a319290d9e0f381a9035610dc237802703f61ae202ac4c1187213041de83c900e60a74517835b0786069c58e8479241e0b3c02a804b19fd015611b807510ba3da46858cff1a0a19e47f280551a1e0d9c65d4a2f805631f2039c35b000e319c03984eb0eaa198467383c9078628bc16782d30d121ae41208bb1184d30a620b841d19f5309e2608c391dce2cea5d8c3bd07861092517c35b19ce2ec490783bd078628bc1de83c31f322b62612c5b50b5e13725d8c0070eaa339c325c64b17622bd416e8b4497630b6c16f8b008c972bbc3258b14945f4864344822d04821092039c3bd0b52318c3fc87df00e5192e1708b0880e7001c3aa85a9077a318c3fc81ab0352198437786490c96009c633835b09be339c36483c9034a0f0c1e385b3190e317401f8a2f03fe0b3c293807310ce1f1441d8c6d06d648646138c2518562ec46188c3b21fe30f2613cc29186a30bc61b90ff175d30961708c27184a0dd4678407388aa11e4237920f00e633cc682407398fa342c67f80731931321e003875518c606ac0d486610dde192432580270052319c64b8455190e332a64bc3bd18c6001c3aa85a90ff220e427b4c8788f211bc6788c9f10be3c9485c8d0c98c706ac0d480070eaa198437786490c96009c0148c6706b6339c1e483c30fe2318c22a847908de321c90782a7059e31743ec8cf11946325c64f4ca399aa42b46664c9f80ea01e4025817f1a2d325e43088ab192e322464787291fd1325e43088ab04f20b9468587291a25321e631846f0b5e0d6c2da84dc98c7001c3aa87f1035606a433086ef0c92192c013863f18ce0d6c2da83c9034a16bc1e183c70fae1efc3ca87930fb2318c62e8041023631b41698f1906da050c4a984dc98db069c6364c6398ce0d6c67381a718c631b62608a651639318e90c8c6d1a663394651867f18c531b666d867b18c6012464b8ca90e52412a631cc63012e31f2631c04520b128be1de83c721f628bc01f833a98bb0ef41e38689046e43ec5178ffd0f2a00fc1c4833a92931f7c3ec87f886b70d6c3e08c67097e252461cc86714cb33fc22f8d04945700bc0158c749293001c330807b0d7a1d1461c8949048213ac51549498d062522515c0070d7a1d143308c3903d21a0c67383bd0b520f1c2d98a2b0ff21f143bf89910ca528ae1de83c30fe21e2421386531456293c1708a6498731a0c1de85af078616a444388230ff21efc40947c18466341a2a1c03f06690d6e003823319ce0f241de829d18ce150c64286bd0e8a19a41ad87c1034e12fc2428b1c8f8312fc68c802b0f823fb469847c1877a16a43e3867d8f821fe22a1cc6719ce08cc00386bd0e8a0ef41e4829d0cd20d6c61c8543097e001c3a286bd0b5e0f0c33e88130fba320c68b8d2b00563fb233ec6830e36221c26382a71e8211e46418d171a56327c025867c91c3025c4704c398d06001c35e8745077a0f2414e866903ce16bc1e185a90a8630e440988870ff21e243ca86530026437261cc4bf0b6615742d785510d060ef41e4829d000e19a40f387450d7a16a41e387d10a3e1dfc3298823110e3d0427889a7140326842af899c910f0f241e1871b098e0b322a1c3bd0b521f143df87f886b712fc633824b88aa079c1de83c3078e16cc67f8d0708be1a0c35c8f411a0a092c3ee87cb2046336c678836b084e344c68783490832291a119c35b0466150c350cc6708c212622a1c46d06b508ce1ad823308db319c2338d0084670d6c67382330a86118463e846d1a1613043938ccb193209e486a8869190d11b62da85af0b5216cc822846d1a35150e1198ce718ba31b4631846d8e4e19bc21fc65b24224352119c35b18ce339c1e483c308c231f46858cff0cde13041698c99012e0114157905915b2336c1198a0086b7319c63e802b218210fc6338ce70d423cfc1ad8c7d0356)) (q (ReplayFast.packedGroup 6 0x854065862f0252212a4f0c4670cea433a198c45b06610e5e0d281a7072e06940d38a3c93932b440e78ab691eb058c1b3464f88d234122b4c06b11e9146e2b4812519810e5e1cb8aa103b22ada1cbc1df03a22b42119c1a5034e2af4551823303a62ba2119c7430b5e16a431041fd8b6a16bc26c4169855a40842ac40878cc21ae202ac7b10aa1001e02a8233000e022404381a9034a06ac0d38169004e25ac4b281cf12bd05a602a8007046602240d281a712c625a40e7896e800f001c02a823307920ef41e18169072e0a740fe81fb0db2079c12489df0c9e194c21288ac872f001c02a8233035206ac28d81e70cd200e4107802707860e5c456c1a5034e25a44b781d11315146e0b48ce70a3606940d389cf09da2afc55281d315fd05a600380550a3608cc67383c9077a06940d38169007200dc041829d115a01ec4f0920f1392322463782af15162a9c0e78ac0939306940d38a2304f22afc4e48a889447069466a8c93195a0abc0d78aa693c3146c00383bd079201540b48039053a22b403d823319ce0f0c167823f084a273c0d281a715ea2afc0e88aa4915b146c00388ad0e8a1d641e383bd00aa05a401c80370cce0cfc1e4829d0466020c67383c3144610ac57184c11e3e278463a8c71191632246378325055e2c124f0c9e104f2335c66a8c93083a0abc5844ae3877a0f0c0d281a7085616d41e485af09ba483c167823f185228f68f98b42944713d428d49e1834a069c8458abf1393073c55248ad800e199c33083bd079201540b48039053a146c67385a909ee1fe430c884107920f0c0d3864b1e3e2c74302ccff1a0e11746824169835206ac0b4863b0c7a009a0b4c00700aa146c11983c903520ef40d588ad004e19243028755049a05a2302cc7d035606a445680270c92001c02a851b0466339c1de83c30c0a01ec3778759139208fc11a8427139e30a451449c9879206941e182cf241e48644f08a23015628f2302cc7d035606a44568027086e015428d823319ce16d41e483bd0b5e0f0c14e8235139233fc66d867300ae181466d84c7214e32624e4c43719c6346434080571392131c8538ca0939310dc2da83c90b5e0f0c30248ad800e146c67383c9077a0f0c0f381e9053a01ec167920f2432273c511423392e201540d288ad007200dc1198c751eca32b2119c055115a0ef41e48039053a2b5c01b8ce7046609e46384233877a0f2402a88ad00720a7467381a518fa09e411948ad835206ac67a4605859e483c26e454d907610aa28dcd0100aa22b40f48ce7079206a41de81a5078e06ac63e851b048608fc11a829d0a9a10dc013803701060cdc4e78cb1154a2a240798af08a9b341c39c88e119fe332c33990d50cb6425a28dc51b0c0a1534470c45919fd1536302851b115a1534347822d054e31f4378821119fe30c4339805111c11816673851b115a01540f4854d0d1e08b41e481a9077a06ac21b802700720a7439c870b139e2fe228dc007115a1534683851b0b6a16bc30284d48a9b31f46738055115a272457182350b6a16bc0d581a709b20374153854c95c7015445681e90b6a06a42d781ab175200e45714ba999ce22b44e488e311ea0a9c63e854d9a0e332c685854d10d24352571c02714db10dc26949c98b6a015445685af04861a247fe89c909a5273e4e78c7c93930f0c1e3904708ee024c1ca8143184d22b61e483c30356069c45689c9059e03724e4c8ad1392133c67f48ad99ce29b44564a5399420aac67148ad99ce31f41e183c9059a0ef4456829d139e2bba505c8230ff127262da85af087a13544e4843d077a0f24456829d1a02015467385b50b5231f44718a0b0962294c22c8d0694a706940d38a53163a021c5518ae301562b5a529c1a90356009c529827912ed294e0d581a719a21ce406e870b1355282e00383bd079222b414e8bba9393272432483bd079222b414e80070c7616d42d484b10dde0f0c8af920e939f09e466549c98b6a10f47c448ad80aa16d40d485af0356079c01c8027086e135468085b50b5212c402a8ce7115a31f24bcc9cf13f6073c50848ad835606a40f38039004e10dc2da81a50b5e069c456896901ba02ac269870b12f226bc39c873b09ca341c68989a70fa245a2456c3bd034a0f0c0d389f1141606bc0e781d119622724529818d0849092e1e483c30356069c06e84cf059d08ce0d78ba882d30a743774055800e339c119805502d2341c33085b507920ef42d788ad092e319c51784d309aa1af43a09017053a092c6158cff1fea336a456c8ad18cd30ae11b851a92930ef42d486b91292095a456c23300aa05a46838c2b10ce22b2615cc7d046601540b48d07000e16d41e483bd0b5230ac0f7829d096233fc80b90b71a1530ae02a823302d2341c00385b507920ef42d785a90b6630bc14e9045216e30aa617c16919fe00ac0258f79185d30c66858c31193130be1198d07186a08dc6174c358b6a01542d484b115c530c628d8cda985f3e2c66d4c2b99aa2eee5dd901697ef335467b90bd19692efe42f807482d308cc0b48d0683231e243fc41698322015400383c9077a19840b486bd0e82181411b829d17ed181633084370d7a3e141e385b3201e1eb4298c7890efd0d760f487c082d3001c0c8805519ce16bc2d9860504823c2480787e306ba15544a98c67177e347465f8d230a62) (ReplayFast.packedGroup 6 0x1bc1e481a5078601cc000845519ce341c230846d0c9e33fc10c800b005200ec01e86a11962332c68584c105a6196c64c8045055e2a9c052807106ce217c42e8cdb1e4a21c434a8ee11e1e07dc791852b068603c40988cba814b056c0af9094805b079c01e80268003341c039806f1a12000421b802d014a0004056843d09323402056c073000210dc065862f007600f46738d0b0e4e02b2065c073000202940658cdb0496012403a8ce72432067a065cd090196002c7ca4219986a34220cfc85d1db240f466d40a5800201cc0528331007600f40cf8ce70e72086426780ad834e332c658865b1a1619bc34f892512563c947ea8f5d00f202b4678815b19a632ea10cc739007a00ec21b8d09199632c464c865b008a01d442f8fd51e4a24ac0fb869f064a19c43378d0d1a1e342c35e87730cce3e120cfc073066200ec00580a50002067c03a80790092011c0ad8caf196e30b40ba8ce0833f01cc198803d014a028c6658cdb0092196c42f8f2503ee078c1e98fd51256217476c819f0d36278481e8c5b0e4a099415a8218866302940008437035206ac3178331066a01d442e8ed919ce332c66d81e71286009c0328c98866b06a40d580430092009c0f38cc88663029400084370c5e0cc4197807486633f544958ce70d36336a197c04919b50296000843700e601bc684802d805200bc016862f014903362678c98814b332c6588669186e0a6c107832f04bd0006039806f034e000467380a5005200bc06684df20c5033668481a50356032c062829b1995029668481a50356033405280cb017d029626f80a4819b342401e8331019a33fc0658ccb0e72252a198c03d001616d42d785a90b6609cc1988f2503c648548224331977e0b960d581a7009601240228cdd19360b2c06e40cd834a030a000c07319ce000486040cb895a3402000cd09034a06ac0008029005a342c3938cff21a232c414d8335018a3434256865920ba3402052c06f034e418a039c007019a018c66d8007019a018c03980cb14a6029403080430cea0b940158c7918fe31cc4908c8910de3e0c32c8c7b0f86322a172c675000e010c03a885d1db240f417282ad1ef633a2172c6751ef6346a052c007008633b46428ce31a5e00ac1ad4073819a131c00380cd00c6032c19880731a323214671802b1fe901ce06580cd0d460cc40398d090d7a001c03080630032006c1de85a9014a19cc7bd802b12421a2c5d440a58196001c0218ce91a2a1ce448f4073800e01840318043054e01cc68c8cdd112240f2039c007008610c40398c8519c600ac34090ae80e7001c021806f034a2194448903d19b231dc65b83b50e7200ac6648aeb13522ae45a8807504be121c42e886100e622ac65782e501c20292448c007008622447ea807500f200ac61e48659902337c015886520790cc61988d1f08c23452490cc8518e631dc646846112411a8e68487450e3a001c066806100c6032c021806f034e247c351802b005a28ac6428c7318ee31c423086731f0631ec039848716391a8e003804301960334031871d1a121d1448f86a3139e3fd4671491f9a3231fc68a802b08ce434a066c0cb019a33fa472cba9109b16bc1e183c70b661dfc3f88812819b001c02180cd08c219cc4728067216a19cc2308c6f109a318a472c461000e010c351802b18f231bc4728c768d4719cc2308f7a819b001c0218ced190a328401589cf00ea217476c80cd1986019c6718681126903366848ced1942321400389cf0d4634bc35e8043005601d442e8f690196006400d806f077a16a4091891f00da34c434780cd054e2ea6090886d8d7a20343a1871a819b273c021802b00ea217443680cc94a733fc4e7c4611a0d096e649900319a9032e003806f1a120f241e1806b00ca0b340658f8704b6273c67381fd15b208cc56b82dd15d5273e037800700d6032c12d83c300ca0f2416684bf19b6342c7c38c99056e2fbc4e78ce68197001c032806b00d201bc62e825f019612fc6738a531932318c42e8ed919b6250c85d8d2e94a728bc64c8d070c9e336c65d8073128632c44488fd50159032e037800700d6317412f806500d2010c6738ba9019632842338c9c819701bc2368c851986338c5298d1f0056025c23280cb1a4e217403980ad19652ea6032806900d6010c5d48c85198632846718a5317752ea6021806b00d201945d485b50b5e31b426c4ba9993a32fc6408cdf18c600ac04b82ab175131b600c8d090d7a19a400d868d0ca60194034806b00861ce46368c95192231bc33a802b00ea21747ea8ed912563f1434f8ca70cb21dcc6524c6d80d201ac631885d1db240b466d4c6380f2431c61e4c5d99ce001c032806b18ba294c631844915c1318e90c8467097e337c1558c9c98bb0f0c0038065079201ac1668ad897632ec466c4c37807a30da62cc46f09b130ee0d281ab187530f60b18c7298770a6405e4c378cd20a6c10549fb986e07440ec89fa986f27ac0e98a5c9423281c4ed81df142130d62568f9498631bb405e4c2f8eae19843774c2b9ec62a0a614c5b50b5e32aa613c5b50b5e32ac0034bbb8056431c04b8ba981962172571c2ab02ce0d1c8788f81042928f63328763048e1ae2511c3c9077a06940d580bf018600f414f484b806a023a317c1a9035607a4035802682530adc33d903a819707944368ed9042e)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d9805b0aa6069c5858ad916222b0403e851b151500ae023800700be3424065805f0055011e0528001008e277c02f805d00b2012c30286831849012e03a8ce6808f34240528131186a011c025808f011a01cc21b862f07520962039cd09005200043028ce700e6341a025c0a51a1230d46144047814a3e5468481ab034a02f436c8029186a011c02580cb11c5012e0008d09014a30d401481311f2a06ac0d280bd0db21bac02386b904aa41340d483bd0b5e0f0c2d483c70b66069c046804b004e01dc3e887c50a3e0ce42a8836b023e05640cc4077877a0f0c21388ac809700041de85af078616a4025861b084e0e5a025c001035216bc1e183c70b66069c3e2855106d605644c18cbb19b60d1c1a78cf8808f029482685b5079216bc1e1805f08a6092c16684d90e361ec4409882d105e0e5a000c0010086029402f847513be114c2bf808c80030004633804b008e069c03b8b1d11c2340203bc0a50096342461a8007018a339c02d805d015a337463f8cbd0cea01da062c059193102b602d805d0ce631f466d8cbb00ef025c0e1894e8097219c683404790ce16d42d784550096010c23d80a500ee33b468c804719c613542da85af01c2134a023c0ad0356069c02b8fd11942011c06e40ad80ba01646718fd1194102960058035000d01de61384550b6a16bc6738f7100e501d667f8cdb1fa23262039c1ab035201cc0138d010e7226ba039c1a703d241cc7d6806f854e33fc66d80570159012e0008c6708f6012c68480070102016411981fc8097342401a802880870004633402b8b6a16bc02c84dc805306940d580bd0dca02fa000c001005630e421b80290c5e0cbc0158437005218bc0008ce700de0f240d483c30356010c2608065099e336c3948d0b004e0b3c15681e700e62862021c02b1a1210dc014862f00021a1c1e485af07860b3402186bd0e8212fc03b871b0e521f7479c8812808710dc014862f0056115468480010d0e198403781a90356012c02180691f96009c39481e70eaa2522025c00319b632640948d0a808710dc014862f19ce336c68588f5197500ae00081a70056010c2378b1c805700ac021c04b19fd00ae01484370c5e00ac12583c3086e00a431783c9059a339c0d581a90056009c0008c9919b60aac51c86b7143100ae01580011a1210dc014862f19ce0f241e1804300ca0b3403a807780321a1c21b807680eb342c68081a503561cac03a8273018a125c66d855909d2223203ac16919b500ae0a78ce70096001c021801900363424000866118fe00ac03a885d1db241cc0318cdd0ab2346c35e87410d06194c06680a4829f00a467380070086006c00086870c5e01a40328a2f02ea336c678814f197505d60038019003634243e081fc829f2b8c64c404b809628bc025802f199634240148131834a06ac14d80bc81c306ac0d382cb00c60372025c029009634240d281ab186202fa043c01b1f19012e6848001010e012a066c6bd077a16a4426880d0241021e00380190cc21a0c00d86bd0ca60f1c2d9853100321a0c00d86bd077a16a43e281208097012c03a8863118e21747b48ed910be001c2188ce70052342400086610b6a0f242d783c30b5216cc04382d3019a1a240338f7b0c4e18c433c8c891e4e33147bf809704b6213c11b90dd01c208ac18d8bf70686059c1bf4087800e018c04340cd887a2ec490c90ec810f3fd404340cb8032006c33083c907861af43a086830ca61ae4065871b014a131c10e82cc819716bc1e183c70b661ea440987d10efd02962da85af0e36036426a40298052339a023c2a7015900a60238029000230e42da85af034e134c1de83c3163a13c41cb842b0fbe109203cc1df03b22dc2038c1d316e900a600080710d12011c68485b50b5e01e416584d5014a2994684800100e21a242d785b50016001c03c82cb008e004c33084d5095a01ec172827306ba00f401d8029019a217c7928cb1199607c467840a588f221aa038c07119b5021e8568ce480e3011c00580011a12084402480a514ca021c06580712432033442e8ed90ab2085c3408d1a819b00a403a40cb8eaa1af434188870e3201e2043c00b000e011c0528a65042200f468480010cc201bc04384810e821a0c4a440ad8d02224a052c8670001021e014804900ea217476c8f690ab23e2c68d407187920f0c167920e808f002c003800100de34242da85af0d0e011c108808700e211cc435824b09b101c6343803d007600a4008800b00263424330807080f3004400980778cc20ef42d486bd0e82194c472871a80e31ca40248d091962332c682807100ee0d9c870885d1a16343476c86bd0ca61dcc687867f126a0332023c001008e336c05280ad019634140ba807910be218c79288c719e2002c003803d0052332c18f90b91a1a1f4486d8d1281e303c454680f5155103c607c80f71505032e2d985a90016001c01d8521034a09048078ae5154603d407c8a87070e2b6a056c00b000e00ec65840a588e609f2043c6870016001c01e81a90b5e16cc0d3875508de3cd4043825707521f341c987e3029e1552039c7e304ad011e0058007007632c466d804700e305d40528d04808f002c003803d199600ec658800108aa254c01483c90786011c39488cf09823c7c6788c991e1e0c7c878834321b1011e7e58cbb008e43843eb8d0c8003) (q (ReplayFast.packedGroup 6 0x302649c4dd088a13da648c6bf09b904660058118991f0f9410587fc991b0cec01f83389917005400580c09417008400980bc8f3f0f943cf85d10ff90b462f88eee843f087c16841498e221c5c32941458292051401346c587ca1e54505433386660d7204fc09f0d89250e2ec81a5230a250c35e80c699131e54411835c990f175421786d51285321628285b6926b0f8c0888934935317e477789a8868b17c41a24c7d89b2135c2499148829b10240a645638bc61e8c15a856309f6049c29d479b8f36174c63e4c8388164692335c3370cd60cea4e7c5f9139d3206034815494db10245364689861e1a2263fc79506b931f608a8c7484170ce4334820a84c30964130805d1e3131ee83683ca98f321ac143424b87f62284125492b821624aa159c3f51d9a22e415988c8906710144194c77905e294a63ac5731d9d31ce2c786b30fd90af61fd86f3057931c62018ed098df17e476e483390662482199c333239131b613382eb053d04e609c90428dbf04fc36f49438432031c2fd868b1285318e3ca8ef298bb446c2134c5b880610a262cc29b067130f662c84dc987716b461cc0af014130de43c90428f1b1a9c3f543138a061eac3c68312986b1b4c7fd4c31827a30b62bf85569853165c0308ed0984f0f8408880b5036d309676682b48393069c0e481c497ef21e40e24345891a1372116c34504592fbe22285f109a52efe01a808c9297255415a42b1801a0372066c5f70262033440a422d87ea0d241589086842304ec11682108d2717e42cb894b1da108b61b68693045a018c0e2420587c20814088833697770c3c3d9836a97631adc12e4ba980b605525b8c3ff08512c2e202842895cb003c0aa4ae380ba3ff2570c2f7012929b60a4916a94a71ecc10c473f8d921cfa51cc0b5053928be2b18eea829b1ee40a6836c9457048c2cb488d8e0e2232188c31102a9213e2fd8411109d0c4618880e3066d28663ca91e68b3b167440349e187ca277e41b891e939f0efc18889a990f23b42402c6e3106e07f2159c2b31009253e34587ba91cb163c472494b826621e23ccc6c9050d08063cc8201067901de06386fb00ed252638b802710de461a4a2c26f1fe11206222848092873bbc090493583fe0cda495c1ff067924863838350923f1b84217491580b201840cb48f58316165a472c6b70fd9238e0a0844b0aad23860f68722919f04f40e6489384d60f2a103c3e1040e1e6419c424b84960aea448c1391dd122364158f3a910f04cc8ae487981ae3eda1a8c5f710290ace1d982b306a121be06c902e8ee703543b9486d840a042c19e486b913621e2433cfad00163ea2432c0670459218e2fd8edc90c30404088802690bf04ec0e644af8b9e12ba42ec1550b2d213e4a2806320b5213635b90988c9f15ec32747c1843a020412e4773819e009a39cc5971de20552395c58f0fd90c4e189877e84170ce419d803f04151c8e1888026859f0b3c39182d28e533bdc83a83ca8e47018c7fe46ff837a3b1401d8fa88dfb20ac0ba46f9886e11fa375c43914d91b9600e81548db33b6c0f946a3813e09c2350c5fb0822205a34fc7150ca50cbe2e9832e8d3720ac0ab46958b0e474a344c40907950ed61f183b48cff194c338867584520daa338c7ad0f6e194a337c6fd0e06194a32cc5f109b1193e22285568c631bfc38286528c5f0fec80c422b903a08aa313c04915c504b6029812c8c370fec8b642378bba08da2dac50523b514861ef90568a3701f48ef44e989fa47d2259c3e922a112661f0914c83e300cc0f8447981d2419223bc04f1fcd0c962f38324856b0fe415a42a58bd60a920fec3e503f904c62fb813088e71a2c436446f80ae43b2236c06918590f1e1ef91b0876b174c88c43978b9645821c3c4031fc10da63918679055e1aec37c4367834a2452195c3dd037507362fc81cc80e719a4039404b8656012a1aec5d923e10d6e12690f280d701ac770434d834a0fac3fe86e70daa16dc2818652866b100c1d64331837a4824060432f9d8a06f404c8102864b0ff440342e587ca043e087879f06750b2e10d8fb4856b178c88642a5891a13b426c41cd881a036c0e6427d8f660db212dc14d20a1092e7668809100a16741a688c8848320fc78642378abe3baa119c40721f908ae1f986f305be1cf210cc5fb0822204a108c13b08120da20fec7950fed067e1ef840320ad05d638380c6829f0f8488e833882631c4c3d7880e82531ec440740e18dda10ba066c70d0ca5032e2778f7c818b1ad43b440ad8f5e400203bc4110bf6031c4098701200101d602e82a480e700f414d820e80df00ec0d98ff71fdd012e0728776805b06a40d5802c808f073c0eb8ab6808701a42a284b2805713ac7de40298002342401d8c3a8003010c0528d09035206ac0008007186a00a40f48027086e01cc121897480530004003802b08aa069c0148fad049601ba014c02b08aa34240528001000e30d40d58ce7005206a4025843708ee341c68080270e7226aa000c02b000216bc2d9805f00ba020403f805900b6154c1e183c9059a069c56c8a87157a2b9c0928077197100ae00085af0b66011c003805f00b6154c015807519d232e46758605211d01d60008047000e0f0c02e83c900b20b3403a802b00be16bc2d9805b0aa6069c302807715c201f48464077996e0aac648407580be) (ReplayFast.packedGroup 6 0x1b54247479d8dce1e743fe4a2d8fde09947ce861a80c7018c516494387d6250a4a2c389177523961d488e48d2b174c34a492b87d2349209ac39102690e761ce892a910f0f7462d40ff81fe221a388c71112890f261e480010d920ef4151434d8bb20d32619c3f92225305603491b891c30f8c43088e1067d276e1fc8c32937b30544ed81dd137930560e981d713712e1e3dc8550970b2e142b8856d18292e165c3856b17093df62fe8f7c94e715942b58a729eff07a481c4f7d93f6281c0ef89da9ef7177c2f085dd17d53de62ef85e115a93dc620983ca9e5717c42a94cab8b5632aa61ac06908a502f600a800b0179307e795869c982f307c60a855f182d307e2b58565183d09ae329826b18693d961f287fc9ec70efc1db83389ebb007400780c09e7f258c0f0898a9e7317643fe48dd87b22372023c5fd008d3c9e2df85bd15613c8e0ee89689e3f111c34b4689834e1a22786c99709c22642784ce8708c239aa77ec5f102b13bae2de85bb16a93ba62ec86fe9dcf0ffc2008f0e808f011c5428ee183ba2a82023c04703a62a0a76dcad503ae2a7a5cecb3b03be2aba5bfcadf03be2a8a03cc5f70d4210442a7859680e301e4038807916fe07745ce407983c201e2038c1d700e13b3e51180069c2f042c07e88789b7f481c55681dd152134d622986410a0d34ce09e857d0aa534c68f981df03b22a8256ccad915bd1c8e77b8723079534be56f81d91579339e70883471b9532f67178e17055a399a657ccaf03ae07845634caf950a07645484cab8b62137256cccab15b11b9600a86e499570b6c56b4c93992617dc1f48d25026202b4329881303221e241df85a50efd324e36b842c990f005c005811e98f310446434897a31a225c30d4c038ba217dc21687f50ff61e3c1db871310292dc62e88cae85070fc42f38282863b04c42fb8b710daa10b2141c81d0fde0b841e682650c3625544ae890919e2216c141831d083d2dc62178cbd076e204a468c35d22fe4612451c6670ddd214e2c48f1503391f9e226855a8c4b2ba43f385f71e961c4c386815716d62c4c59284051026300c4d389a3156e18941ea8aff04ca0b741ef81210baa17445ac8b5f01561b2c63c910486bf0d7c676480b874a0f1a3f3c3a5012a0e945b68cab15a2179c0d182f715fe0bc4589826507f62dac3798b2507a61fbc16c83df16e22cd41868ca511a2214c4648b6512ba228c457880b05761e841a48cad16be1f9c1ae91c90f02324a3f3cab7008e03e454d83270afe1f9a5b8c3df16e132ae1d28caa99bf0c34678435787960d5c1664cb38cc2199c3f24c1187ba32ca274c5d309d12c2e1ee8b0a810f337c043865285630164158808c98171aac3f5436386c60f2a601c3dd080a339a51ccc0b18060dd46084201873e08020fdc1fb147134ae20881a507d63bdc4a1477b816a04140db436386c61dea1afc21907ba316c20885fb0b2e0d7c6148f1b018e06943bd83cb013e0a340db82d51e5d34a60c385969a4f007400b80dc810f021c01080dc9a4b1ba4691c7910fed321e0d38ef7190d1dee074877a83ff0e740ff808304ad1dee3bd83188407020c101825c875f0ebc18e90e29a3b0f5468e4d218752066a67dd1c901f633ec8fc4d1f9e260c1268ec5c322052b861d18ae09a37174428f4d1987a6345e18690e29a0303248fc4ca78bae04146804135826a329a68ac8d9056928ae2fc8a2a994b09946524d0f896633b2686c40320fd342e8a9842899970ffc6654ccd87be0ffc6664d0987be32b2683c3cd064d340605b81b885970c541654cfba4121dca2cec29906090ace76687ef0b3a0aca67cc95124120cc47d4920099ef1eac3da86d299eb322c5df413990f204e40134cf381ee47ba678c26507a6214a676c3dd20d533ae17e8fa088f711ec80942cb87260b2a649c0ef064d19662f88c930cb10896355807d044a0972674c00d003a047263dd1c9241204721c5d18506ba0fac0d2840318b625448e4842b0716012c17882f718f5339e1d2842886cf17e40d28ef70bae0d9c2468ef1135103861f480e083230fa40c84ce587d20f2a671c1890b2d097e1d486b504bd33864118cac99bf007c00c80dc8c4b0f6c312435386ee0d4a66ec3f5220d336e3be85050631336618b836a88e311c40464cd7a022095a66ac2f719a70e948a7476f8ede131c3b44cd18f263bca12cc1e703d20962667c57f0f721faa666c83b19970e3c2134cad8ba2463a5fbc40322b102ce0d385f90baa12342db8eef0dda14040598f02817f211465640b9806a02fa059c0b9016605145fb4cc988063bf2662c2f708060f6c7cc4cc3824e328a660c6e10fe932fe3d188da997b02b465ac5d5196932863c98ca099771bc416b4cb9818e0b1c78d4cb78802464265ac6e70f221fd2217c5d5085e1fe436a86e720f132ce1c5842699631b841d842c98f260b22657c7930fe9294e4118a52995b0e942134cab87be316a654c5890a3d329e18a82ca859316243f6409f8592027a652c3f50de6178c889428187660c741404ca387f21e8c7cd82b48ad3199410645298f72050c294856918591f9e3c087e6994316243f34c9f88020bb42134c9d80960f2a64dc2a3053e00f48524c998876147a64bc3e523011e1e1f2839b16a51e163c3862b0f093256200852085070f3c141469f8e1e1a7a572cc8b15ca))) (q (q (ReplayFast.packedGroup 6 0x53c73b854f1bc612fc7ad867b1d3d053e237814f111d0c1e7508455098239dc162824d00b237fc190830708fa0234285804d0ad30d1c6f1450b9c863a8404a8181082e149419e8db50a16310223ecea1006e020c292833d171a36d2183c15b02ee023401b8db48603115426f837f0542093412190470a9e14ac7128e911d4237fc1808de311860d1c029816b10e23fe4798414f918e4282026cf591fd50116026817f0f9a1efc3e587c5008a0dfc01b8039067a053c6ff42a1860e39da022c04d008a00d4024868508aa1ae43b1875500720a843df87cd006e0cf40bf87c51bfe390c23e831f064236f223ecbf104f63a6a0a7c5251d223a846da83210a162ffa022c0490d0a115435c874b0ec61d5438e87cb0f8a0b14022404d80921a1422a86b90f961f140a7837f0eaa012434284550d721f143e5814f06fe1d2c3b182c50e3a01160268e770982364c7c480451d363a7c7128e430d7611f2026c0490d0a1ae43a587630e3a1f146b68d6f1aa635c42a784c10d76352469c804d08fa3e246a7447d855e19ec10b893720e10dfe6b58e9108ca3a121adc02f1e610b16748845f1ad5053e024868508aa1ae438e817f0f9a1efc3e587c5058a0c1c3aa874b00de0d6c7218e9f012a105c0be8e431a263a8474d814f0ad2426c18d8e250706015c7ab855886b7393c75e84171c9e3ae475f835b1bfe053c13d832118ba3acc5f8435b9a5a0d6c84d82731c560c2602b82ad0ab22224171414f9bfe09ec1908bf3029e2ff2183ce9108ae3a12162c7c5210239da0fbc059011905fe3e287cd1cc101be23e82532109012635686b11f36012418487c51255012635880490f8a1efc3e686550d5e19943308f9b00de05fc4628f2503ee0b146ff8e611d42390c190827b03e50b163998e2d1c7e37ac19082c483ef3a6c72d8e3b08322b7a0bfc17f0cc219943e687bf0f8a07dc74d8e5b1c7637e474b8419064205f41c141f7860e05fc024806f0d62199432a87cd0f7e1a143e281f71bfe39dc7308ea11c860c8413d81f310fe3b640be838306fe0b7c1a1846f15c638920fbc17f00922eac03786b10cc2199435786550f9a1efc3e287331c5a37ac71f8321058a07dc44242c59bd607d40f98d7304e60b12183c17f009201bc7cd86b10cc2199435787cd0f7e1a143e290470f721ec4571854f06020c1c3168e5b1bba0d1c70f43019cc23a846ff8de306023892316c7310e421ccc71a84bf1c790c1e604881d18190c060b5834706420dfa0bfc06f1f361ac433086ad0cca19543e687bf0f961f140bf42c5a30a212a0bfce571d2237d47448e8d0e421ccc39883211d1638dc73c84bf1cd60c1c184817f04e61b62024c06f1f361ac433086ad0cca18dc31e863b0f9a1efc34287cb0f8a012472b8d611d2237d47448e8d0e421ccc398802f1d1638dc73c90b9097e21fc7358ed902fe1c6c649830082ff0a9c162846f1c3901263e287bf0f9a195435786650d5a1ac47cd806f175619845fc80491ad635546a58d670e661cc41908d511abe05fc44288c703ef24fc3c2856f0ac20e0c0fb881d0f6207f460341f783fa30020bfc1f304e63dda024c46508be07dc31680491caa39843908e53097e3972024c17f009118b67508e731d021c8425f8e9c83ef37cc6ff8df10e4212fc6fd4049805e0c840fb8f3110fe22141a18ed9118e24fc1c187830c5a012420d8e768093153c8078c05215201246f182170e660a9c1838dc8980b389470d8721097e38825fccd6508be39bc72d8df91d2e153c0bf802f1bba3cc41a18347201e387a5fac3211d192eae7cd86b10d5e303c03786b10cc21abc3df87c5125632d43fa8bf51826172c3658c1910423a6a037c6b10cc21ab435787bf0f961f148c281fd16e224ac3fb8cb50fea172c60d8bab180a30845fc8c1d184615ac07c80ab1b5e01bc6bd4c49903e31227cdc6610f7e1f144394f999ace0c846aa45b18b62169c28f4f8d98b602541ed83029f1710a488f84050f752d465a884e116b5212e05e884a9d670f647b184269693139c5a44e639be63acc1908e629f1301ac3dc900e8233005c08c4c5d87b631727c3cd6b02fe39827c2c3d91ec610a2439c3df0fed1466705851910e53e0e41c835c9ea721043fc4f278b1a3ec2661c30d198534961ef912489e313c47af4bbb85ee0f6c83b4811907646fa2c9c7951ec900a62c985bf1e4e16ec55980291a4a2ab47a98abb103e1e4c7798aa50b722ae45dd88110b7e16ec5598d25155a1e7c554837506f62aac5418c6f1a6120462df8f270b762acc2dc8ab90b7e34945568f270b762acc3c98ef3154a0f3c7a98abb07e6207c2c982e1083e2354766861b10213e06170841e9ea716fc4b289691e4e0c76411831c9a4b16fc2dd8d098d0e2aca658c3df107e247a5ddc6c90c5e204655386e79e2634c2354c375083d1a1e41d8d088997103c40840298052132a2dcc6e10a4f20dc5b840298052137c2df85bb15663c9c29386e11572139c55785858b0a1aa423f452789be3c9c2dc83b08053137c2df8f270052132c3438447155e139c55c86e1106e1d9a265c5bf09be16ec5598f270b72132c55784e719622ae2265c96512d20ec437386d50ca61e3c27f85850a3d00a679385bf091a137c2dd8ab312ca25a42dc868d09963d4c1d886c90dce1b54329878f09fe149c01485b6891f) (ReplayFast.packedGroup 6 0x15c425443f9c6e18ec00987ed0f2a083c21f8df488d31d541914465805e10dc30282530001117e4de897886472fcc27b417d875202320a7c419012a262a031c01300361154047802e80ab10dc76f8df2809b39e422c8e86805f1154321863b086e2eac232804d08be11a402a86b90cf618dc38e875f0ec6053c0be84cd064600bc510835b1d123a2c32e827b0cf21aec0318b9f10fe220c49888ab0dee207c17144cd88ca10dc026845f08aa18ec32180550d721d7c31b801303fa083202ac437009a117c35a805486b710dc735432388d237d20bec4691c6d015602a8a3902fa10dc026845f0f8a1f44454846914ca009400d8013087639ac7478e8d064637d42668e1d127a24bc29585351b5e37640aa815108123ccc539811c864711a421b804d08be1f1474787d11d1a1dc43c188a882fb08f40ad8437009a117c02a87c50fa2206451c88a9127e0d6c2348437009a117c532846509be006c0098e6b1d1e3a343b887831bea13340be8e1d06460d2449e8a490bba14cc2dd8f51206a143a3c1c02f2172197c190878286b7056c21b804d08be115402a87c50fa228e4454846914ca11945d583431d1a22141ad8df4910b056c31d801b002613340be831b041e3bcc27b417d9d1e251c70e4055947222a449f8437009a115453284651756009400d84390876053c02a817d07be4484214817909ee100c44285d503363bf42db488593ae206c4e9417d886e013422a8a6508ca2eac46f84f680ab10dc0a7893f009a11545328465175629d4410888502fa01548f58a47140e17ec51e8eee940f009400d8159140e04ac50e4a75886e053c51c88a90836297a51cc93f086e013422f87df074a053c51c888514be207c540488590422212523ca471042292a51cc437009a117c3ef83a9074a1f643e6893f04320d740384a1d88d23762454ce5708d310dc026845f175611a40018571047a296a234c04d086e11542348a6508ca2eac4d3856b087210ec27b823d0baa40c41284469886e013422f8bab047a1ad450e856b1441117e784845f08d239b2026c465009a22a43af8a751ac122a66b0823d086e053c0268465175618ec009843b14b629d43aa87630d6a28e40fe820d0fb21efc6a58d550aa2168c3fd91bf07d235946a8827b115129d621b8d5d08ba358a51ccbab047a296c0268465086e10ec3aa86b503fa1fd443985a30aa22e1c3e68d55147215ac50e423d8f2608f2539c51f0ba6045a232c46517e1298e2fb82c4927f2eac4d348859036298a3c1c885127e1e0a51ec5d509ed237e2fb85d51ddd1b762ea87f884a329dc53a881b14f508f621d8d1a809b2eac21b84550c8618ec6338d5d1ac211742328d630d7201341d28d5504a2354411e8a3d1a9a352c27b80570d021b745088a5b0a5617c42218eef11be12a42558f251aca07d469b4a5b94e629f42b08a748dbb10dc6ae868100ae11746b187bf134e35a42b286dd1f1d15c621b843b2105094616c84550c76190c6b084371aba11746b186b919a601366b084371aba11746b18bab04a2000c6b4852d14b615c42748d61009a354421b8251029e357422e8d630fbe105c6aa4a5b886e10ec8418a7c84a32eac4d3804d1aa2115431d86431ac210dc6ae845d1ac61ae42b2857102fa208420c89d3075235520beca5f14b6206c53180558be60152026cd61086e190c23284551aba11746b18a3d1a9618ec35c823d1a9a09446aa8bab02fa13a420d814f00061f446b48f9906920132274c43b14ba270c2b2856b0c12296c52b80031f8613a47be4bab97562fe422f846518ce2fca5fccbab08ca13d45d58465086e2fe46348bf297f32eac232843708aa190c31d8a6508d2184c73b8e6d02f61ae45fc841b083a394c1288e3297f3009400d896313160ea40cd819f0b96471c88a815897572eac5f88bf38c2644f25f8cd61086e39e422d8e6a975710dc5328c6a970f10dc21d8b86971b17248ff46eb8bd61baa30bc5eb0b6d184e21c843b0c26185c2db4ae380ae0ab480d855888cb119421b8d5d08ae357a02ac43708760152508c5cf193127ee21b89c98d6e022424248899a0a3bba440c3d9085521c630786151ddd119621b846508be39a2434c0350911212e39381688f7318d431f86ee80c70a9c15782ad1b1e018c70e47858bde187a398c3dd065d1c862c485248df327ec50845698b9615a236cc4fb0b4247ba358c6b30df11abe3ed84288d0b20043908a808cf71a0c8724665808e272454d4655995e2a6c5a181d515a118f66df8a9b1686076c55b46378eaa1ae214bc297205918b66988ad11686074455b46278f6a15422b4c3df1ea5017602e823f011d142e6bc845d1af500e602e8039046a023a174c86905d111f640f917c86ff0f740db430787b60bec215430187ca172c8c142c5880a3d320bfc5ef0806165a027c48d1e5901166978ae880071f140228003009e090c712404f8f9a1f2c3e2804f1f0e3a42027c7c50f960dfc1628003008a1ad422a817f0f7e013a0a7c2c51ced013e7508e251ad639dc7a084c11bfe364c01790f1110242e2001c7c50f961efc3e6817f008a0c0422a86851d223a84742800304a628f41628f871ad637fc73b802f0a9e15a4798400386023a1422a8e43060e364c02782ab029e0b146b58e770a9e378c1a38627042a000c7e7414f82fa3a841268dff0642)) (q (ReplayFast.packedGroup 6 0xc0178039009a014420d800480a3004c00d802f08aa000c21b909d203e1f643e685570a4a188c52d404d807210dc1298255000a106471984571c6900e621b80391cda118c734403988ba115c73d4005886e395422b8e5280070d6c001804d00c61ad41ad802f00c6000c02682431c3a015c73c82551cae093402a82531c6e10dc002803905421cec52f805d0f7e3a3c7c78f5700a101767468eb30642290a028ca5f004a004c1a490a30702292c18d831f02b60ffc6d78c11022d00e63e887c51d1a3a3c19080339f1e0d247ab837c800b00bc031835b0006013412a8e5704a6105c71b400380c600bc00282551cae00e40198063005e001412a824d04a601741ad8051000638147068733083201d43a5901d1c0d01d604a8a5e800700cc74880390066018c017800504aa0934129805d0832000c13d87330d6a297c62e8a30800700e420c835b00a2015c001802f000a017422a801b00261efc74c8f8f0692061c4474051807200cc0178063000a090c02e8e291c561ccc20c825504a6025435a8a5e8007018c01780050486387401c803300c600bc00282550486094c02e835b00ae1a0403a888b08ee000c028407584aa0934792812d1c1a01d404b412d9d1a3a2432f827b03e60c8472b40979c0a37bc399841910e6297a03ac71d0e963a2c03a901d1c0901d67448e8d0cbe136c13d86bb0d99000e1ad868100c600e423b80570ab200bc0028255000601d46c584c71ccd01d61ad868100c600e423b80570ab200bc002824d00ba115400d80130832245c04680751b12131c703407582b601d41c188c51e4a3a3432f81f304f63a2203ac31f064236e40c08de68073018c017800504a638da019c063005e00141298e37000a1f143e88063005e0954121824d04a601741ad8e1d0d0200cc02b8e8900a2222c79280391be901462ac821700a23e3c65e84c71b15014675d84c71b2d00ce02e8e8906b6018c0178005048609543e88e1d0d0211dc4458f25006600e632e827b03e62fd472b403386b6018c0178005049a090c12a87d10f8a38743408477111e244446380c9004a006c6f78e091c160d2428c87710f4e14ac20b812d1df1001674380050e3a025c02e835b00c600bc22a86430036004c3398d8f1d12195c01c80511c3a08fc11d8e571c6e01d4499803306d20a9c7458f190e9e0d0c74884190d3a24a40c3c08d118e04b60ad838080eb0d6c002867300ba3a2432b871d124e1a72019c71d115624cc1718369083200cc74540518e3a018c0288e370556408423b40518ea20be41798e8b056e289a01cc35b005e018c00280971b1e017474480391bea10dc009802104e609fc28584ef018100e632b86730e3a091411a8e37052e3872019c74f1d21001604b835b00c600bc22a863b086e006c0098021011a3a1c3398d8f000a09cc0198df5048a00e41078e371c3a42ac28580c120f6282a019c00504e601741ad8e871d12025c6c784370c0a00bc22a8013087210ec010827b04fe38dc28580750182387425585b709863a2c38f86bb056e401449b846e800b0d6c04b8e871b1e014402e8e890ce6004c22a801b005e023403182611bea00140f1887f1ed2110c43f8ed906b6014402e8e8902b6018c017852b03ea3a3c29a8dd9030e060472b8daf1f1e424c70e8417053500166c78005006636bc0c0818d1bb2410c72b81c3025a285470e872f053708ec71b42618cae0d6c3398455005e018c12280391c6e3874397829683eb195c3398f25124a07d470e823b1c6e1cbc34e41f59e4a249443f8ed90cae014433986430c9a085c7f582b706863a2c3dd880d0d3a1cb47484097812e3a1a0b4c5ef0b6d025e04b805d1d12131c745814f8e3e26ba04bc4ef0e3a017404b874f0eca13140098455003600bc046835b00c63a1c71b8e8b1d1219cc35d814f00722b8c70e414f9d0e190c010814f1fa602e41f3829f18da0f047aa8d2918de09820a7ce891bea195c0b48d7a812f1c7402e835b00c600bc04b814f048a3a1c6bd8df51d1219cc32d8169a42207d20a7c05d0edd025e0178fd305f21dba02ec35b00c6115400980210d92119402e84ad08d20c8c060871d0eba1d143ac82730536025c0a78168835f168c76241699d0e37d46d786730cb600cc909414f805e008405c8439087606d485f409786b6018c0178e870ce6363c71b8df51d163a44157865b0d3a248c4938ed9115640b41718e1d083208fc72b405d88720174254843b00c61b2423280970b6e17ac2f884c50bf2053c0b48d9512dd05a66c1801308aa006c017808d030236dc0dc81af12d1053e0098455003600bc0468063004a094c126825512a2053c0ac8ccd0c59053e4a8823d004a004c0cc811f07ca1e547b184250c59025e02e84a906b600bc22a84370026142c444814f1c6e01d470e805709863a2c2628d8f012e0adc7e7846e829f12a4444814f02d2130c74541698e4e26ba0a7c2d900c600bc22a801b00261d64748808d0752053c72b405d80c61b24232835b005e1154009846906461c743ae87450eb210fc7258d831d6a3adc02e8e6508320d6c33c871d0026115400d802f011a018c371816904f2380c01c8e2700ae0ab41734169a38228a202ec24900ba380c713827900ae05a221fc71d00261154017835b00c610dc339850b1c6e3a2c371843f049201746fa8e1d04f2) (ReplayFast.packedGroup 6 0x26d21abc0330ea21d143a784c7012a46fc2d185fd049e0e9c11a4057806613bc02b803286870f6c5fb42ad90120fcc1fd870b146d01361ae851d239100ce0198381055a0132163c1df13150ab62f685cb068501364d3812d006726bc37883810c92190c38d82ad0066115c4da896f0bce0b1c4d3881b009a256c489817d0b1e162419689911ea22672163c437087217ac2e48b8d09aa1b2416380011ddd00ce32186490e3600cc2d185eb134e13442d782ad08ae0094326802108320fac8e4833104ce117c20082ed1dfe0d5c1e583290631117e0ba89a68067190c324871b055a10dc21c84d5030e0b1c0198eef0b9610644d342ad8c86192438d83810c76130c15686190c2a13b477783bd0ff601ec88888ac855b130c32186490e360e0478989a707460d6c2c782ad09ed115e21b84390bf2036c26a44558bbe46d4500806e82eb05d44c543818c92190c1c0871b1e2600144d3817506b632544c5405585da0152221c83b223d10fe21c8a0b0baa12c2212c3a3134d106632486430e363c4c1d1437d86fa26ba1d1c96903a625ba1c1c3dd08490e06002812d134d0df6272899686d310441be412d86d21044096837d90460b52096c36914a60da420885fb025a009400d885c86d304b41adc96f02fb075c4b1412d82fa05d40968309131505f60be800306b6047c4c8435b90460374328835b1316077c4a1896886b70e9c04a8cb91f190d0e4118eef07860ef433e881286131014184431f880a14820bec58f01ba17f42fb831f068613dc156812d8ffe17f409686f9105e05f44b743438bee10dc00d843900423dbc269431f8b1e3c6c19d84c7063e037419685f70822338c17389908677031c3e386a0865b26bc273899086472d442728b4885cf0b9c73d832188c2357a18fc7dd0f960862184c82f238505f60e9898b074e05f206ec82b01b90b9e21b8e6881bb17dc06e417583b225ba06ec709086e006c21c80210e0e13740ba80dc85c707840ef89b885a3104416a42af8dc24612156c1a50bae3bba155c5bf0b7a27c2127c83f230a1b8c65885d907d6093a153c79510760d72150c35d0eb61ff214dc5f9030d0a5e37191e484ff1b848f24053886e10ec2bf85f500a509862ec83eb230a247c130427d87d21b8c3fb427b87d244aa02bc5d500ad09863718330849f0084198411f8b1e27ea08bc025002610ec08f81170f261744654424d907e08f637191be8477100c3c3423598e2117a10bc7d90a49085620883ac83eb23bc24f41f38f2a0f9419d41f1861e102c13e41e3843647343e5825c831b17d46994187834a17647774181880646a20bec969161626d20b4c40b128902462ef847c80df3d14306405788724752002c00300ae001458e405d8b9213b47af40578b9613c2026c96f236a26d2002c5cb087210ec00240398f0a2c72019c01b00263e54003402f898e188a002c1a702d1000e00d801308aa00bc0468057007200cc01786430c76000c03791568007015c21b8605000617a42e58eee8007000c002845d0026006c22a802f011e00cc02b8039086e18141d1817d048a37dc309804d0c8619344d085610a5a14bc7498ddb030201746d8831f1f160f6451f405780ae000a031c40321bd014e09e8552800b00cc0318187086e394c31d802f0c8601bc7198cff000a115400d8013011e0234826824d02b637c40298dd5030236ac18f8383118a3c940f8827b04f239bc6bc84ad08d1014e21b8e19068e014c1c088c31db2156410a8e710556131c6c64063800a000c0178455086e006c0098e6d011e02340ad8063049e091411d804d1be238648498dab0302375419683472049018e21b8e3300c602420bec613012902460028033086e1814736809114ba184c73b873709ea297a048c005000615ac11e8a5680c7004c22a801b005e0234001915700af269c2b5823d133901562008f72807300144c54033800600e40198005000600bc22a801b0026023421b8e690c0e262c79389a68067000c019802f00c60954129800508aa006c009808d02b6188c04a84e88067000c002802f08aa006c009803300aa02440ad8845108613a202ac00308ae00cc3a98e7d0e9239fc38e8455005e078c71a8005049a090c02a8e1b04f60c22019c00308ae115401787df1caa0014321863b0d721f4412682430f8a3a0402a8e1b1d060c8402b8032800b001400181f508ae05f401c8455005e1f7c72a81e3082e38d20bec00303ea1174002802f08aa006c009808f031a05f402681f30eca085a0f9c005086e0634302861308aa07ca0c6c455000a1054001875f0fa21f1445686130319085e20b8e3883eb00bc22a801b0026023c21b81f51ca605f601784550036004c0be41f5886e07d400282170eca105c719421788aa001421b8cff03ea184c0f941f5886e11540178005000600e40f18e330fbe105c72941f389ee000c11e85d505a2296a0f1c6430c7640a20c6c4f70ae2284452d4187805e09540314005805e115400d8013000a023a028c41b00a10016001802f000a093c12a8187086e063422e841d1c65063620e8e38800b000c01780051cc2105c7218253030f061c22e8e94830f10dc73b412d92d207444b740978bde01d62e6861e80bb10ec82f4005800a000c017841b0c76190c026806f00a31074716404d809a117472c404d886e394a002c4370542))))) (q (q (q (ReplayFast.packedGroup 6 0x203a2d4c5d9230a0d7428588a28ae317b42e58813024220522acc5cd23650d2e389870d05350d1e1a583471c2515366e683491b8501fe042807f004d14ce3fc85a30b52204c77b80ac8007026401d80028a3b3b441db81bc870318fc1c4830f0c8218d41c045198b9617bc1f58ec521ee48247f085970132000a285c3e9032224ac3fd86d70535048634587fb0d7a0482274c6bd0d1a0a6a096c4ed1f2e069424685eb0b9215dc2c6812d0b6e3f847de904301d6102464044db89f6177429c44d187be1532001c0031da513360018730898b000c470426b800609aa25ac0031c2d12ae00188528953000c391447d8006218218ec003063911de0018c02828b000c0a24139800604e2237c003112111a60018cf688cb000c61b442f800610ba231c00319f50526001814888bf000c34f4457800631f222ac0030cdd033600180cc887f000c349443b8006273a21cc00310dd10de0018878884b000c4a4441980061dca1e2c0030e5101de0018076865f000c19740ad800602b21d1c0030da50e06001867e869b000c1a6437f800618c21bec0030ce10d6e0019204865b000c78a43078006482a173c00323f90b8e00186d08207000c08142cf80063e4a163c0030f1d048600181208537000c32940278006009a094c5f30251061e7718b3a82fb023401b81be80b700dc02d9026825b000c276848d0b9a06942f585b7025a02dc43c817581ce3bc41db8ec4825b173425841078006482490240dd889a40da05dc3c507760cda045cd9b1a7a05746a1402d800619a48034007800600b40034087801e3f1a002c795020d000e00289a7010e000c14d8174810f000c00289a7058e25a2019c8fb11d9001606e8033010e269c002808b034a21c4375408b8006262c4b181db12d1021e0018f3e80a7139c037861a802723d462d4003800617e40018053134e061c00940258bf60aaa009c19f08ad000e02989a70746004c00184390bae02ec37684b4802725bc09689af0006014c4d380330c92190c31d8437087219341be89970b7a00940be8f1700260b8c043897f09ba19642fb89b510361bcc22a402580a61092010c83b1a1d006e2ef861a8027000c1ed80330c86004c20082ed04ce24e404582ce8027000c32180250036004c0108f1917763dfa171c40105da24ea11ac403060d083617d9142825b000c17d88451f42000c17d88450c76004c04a839b041a1b8c11a400380a6269c096800308ad0aae4148f4a84e320ec0fe425185e20e0a127c4790795063642286b30fd5053e6858094825b04b4001c003002600844a885d9018212b4408412d80a60b8c4d3411f87f628b2001c18d025a000c29083a71076047c8d3412d825a014c4d38033086e0afc1ad4003800604b40198437029d000e1278003031a04b402989a7087e0cb42eb83dd0e6a0b9a127c003025a006c21f901320d10636658812c829f0afc58e412d80a6269c0968f0d029e39f4096818d0c9218ec3778c2f0ea6093c00187e30129093e35a8a1a831b04b4324863b0036004c12786ef031a0bf404782e71435093e73e814f8d9200cc21b8fa3102104b6324863b049e09c4377812d1cfa09440a78e7a84a300cc73f412d80a6269c127827105561adc09684370c9218ec3778033087620ec343881110e63a142d187bf04a2154450f855f1d563ab43428eae86af100478243298d9618ba155c7dd04e2192431d86ef0fae21ca138c83f0555093e21b803309ae10e426985f900a6269c32486430c7619341be808705ea1acc0c6c033107e1db2029c033086e10e400280530c22186426940538066001421b843900a618546e0405788b2119c6ae405380661bac2b483df000a183c77783c30d5d00ce02989a7006617340d28eef00a617ac4d340338066014c4d3805710922cb202bc0571315045e2e58fbe81bb1634002405780a6269c002896903b616344b1405380661bc406e8057022e014c12785df086e10ec4cb8381131616f41f9880902ea07840ef895b12c625a4489860d0aba000c4c88695031a2802127c033049e09c4171c19f074509c602b80330026008420c840304e20b8c060427188ae192401983570832100c0d38025002600841bf8f070ba6047441b8307110e09c419444579e46258a20cc033049e0e8a1abc70b00650ab650c8c7a81170e3477f40538066014c1d1824f02e9014e01980571e1a014c2fc82ad1316100c2cb808b04810b8e4228306855b07844b1858f0d61022e01984370036004c3a682fd090611fc0c4808a855710dc00d80130d621acc2418ceb20dd097e08e81be822f00cc06e89b480a700cc06e89b506ae00cc3a78745022e097c0298f3e84bf46147be41178bbe0d5c08b805700661d3c3a282ab04be137c156860d1316077c4b483b514010ab601986f112323b3415642aba30a0aaa11ac3db22360c1a08bc0330ea21d143a78117046a450c8c282c713d508d601987450e9e46140ef8968822f00cc3a2874f022e4614171411784be00cc3a887450e9e46145b88117046a26e44fa89e313d615b407b8ccd10e636ec4f387db06ee36a211ac0330e9e1d148c285fd0986131c0ee82351385097e019870b00661d3c1ab8745230a1d4427984c3098e36fc8c280dd0832097c8fc83a28833293c40f8a6884bf006c3218f19000625d412f8189038e0e8a1c0c98b103e) (q (ReplayFast.packedGroup 6 0x2fba3a6c7810ad116562fa914a8a27144c2ca85168cd70c3c1c4866b06b642ca3a5c30f070a24d453680268e93099c1dc8315053e1bac01e80268e8b3a542308e768e7f099c177837d018a326a36ac6e3104a4612008c6270ba6069400845b18c4e17c42e981a50ae613f42a88011889e3eac24984950021147e2198435119513fe2768f1c895f173c3c985b10a3e12bc27f86d505351cee1f585d919f11ce641385cb0fb61f3c3fc83b721cd1cd6032895284670bac1194733879e3e020bac1a502ea16da1a5c3dd06951cc61f58ee88e5f1b2440c9184855710141ef85d505551cb61f381bc8e530efc77d47138b1a1e12369c73f0dc91afe35e8c908d63199c081c6bf0535004600881028d27004438940cf8022033a31bc0110c6d0aae00882aa8c870044321465f80221b4a001c0110005136600884d880ff004403f44e9802213a2090c0110241142e008850a8b5300442d4429d80220a722b8c0110ae100b6008802c870300441c04631802218c2096c011025916be00885ae820f004408344cd80221332262c011098909ae008826a896b004425a44ab802212aa23ec01108f90c76008831c88ef004423b41458022051209cc011027111be008846e88d30044234446580221192059c011016510be008842e88c7004423141498022052222fc01108bd115e008845688ab004422a40cd8022033221fc011087d10e600886b0886f004421c4419802210da1d1c011083101de0088076865f004419740ad802202b21bfc01107450d36008834c86fb00441bf435b80220df2196c01106b50c1e008832c85d3004418342e780220b9a171c01105c50b1e00882c68537004414d40278022009a13cc27905d114b659e8ab103a22b2a0dcc1b703720edc2d1859686a7175466040238a5a391200fc3fb1da900464b8801106a6007c01186ed0cbe0ea41564011803e1a4c00889868e4f1d843ab9184857b099415e44f18b1613c2046c53f0b6d007e4b8835305fa261c1a9801f011a20dc4d181df04c22592391c40d19c9040e16381028c4f13f42b985f1089a189a081c5d3020631d2389c83b07be10ba386c5d50ff90b2e41c9066819f03540678027028a0b2a1b2c36506c20f2a385cf5d18f506be0d785968e1312fc24246f98c8e1bba309c1890c251bde3d6831706d91bb63c991e68dd70bbc77a46e587d63ce2369c14503991b461d081f289b7157c26d4251880209420c0c3d9030115561bb8cc28037206c00d4173904a05ca28cc5f50aa907ae0f585188d9b0f6c64f41f1871207c215bc5d50f3908b615b822c8d7730a439c42b387ea0aca125c7ef04951ac60d389a88507068c141469f87a63292059c409016519163728ae488af17c422b43ab8bc630ca135c45504d50a061d58280884b1914212410f8742043a05fc2fd017d10ee1ca8cce83db07b421d4077905601da321c3df080a0aae414864305550b56202882f05a915c641385708caf114c26b43538cae261c1a9869392ca077c34f46578cae25ac1a98965011a074c4d1435393561a4c1a9869f811a268a1a9c65712d61ac435d81eb080225ec20289b11036006c4aa86f30cae25ac2f387ef03460d4c4c183ed0bb247844c0830d19e225dc764899309ca1a7a35dc65712d60b648b986b183ae257a349c6b1011a1a4a358c08d1356261c0f58411136220742048983081a25ec8e480ef12a2028c1f585d91346006c4aa88b10d621b243fe87810f2a1abc4c046b1903a006c4aa89090bbe475c115897709ca3b244c946af86ea0c34683423d907e32c41ef85d9047a0cc234fc67b0e790a861f585d905411a762bc9137027a47dc26085568d2b0b5c182408d86020232349c96b134607644c34529872a14a229ec53d0a0d00be2c6802e8d0b1fbc13286f304951a063e782188a9b17640dc43478d020d1c2a68dc6868f0d3c1a38e0e8d0338c41a38dcc802345cc4b883a5002119fe186811e8cfb21ec882467b8d92204233cc81d1945195e0d384030cad18ee2e4863a8ce705bc69d42598bd644220f4c58d00b9079e20683048033171c8b0401183d2004400c81e719ae0962169c7a305a519be3c08326811b45942c5898d22ca1634011858118f6162c0088019011a19bc322857708a604744af898101ee34fc4b289710ce605e40ed8da3074a261a339c4611b6205e43f18da08ce334fc6d5845b1b5919be8b285811331197e35a82588cbb20e489d41eb83da07ac0d283eb07950d4e0d283528caf0f7c77b465381122ec21a9c3ff07ba3bda169c30d06a505ce3678173102a168c2d687fb07761b1a0b9c3b707821fec2d386c6805b101c13382d3034a0f9c1e58315062e00b405780b5004d057e0af8d471ba605cc6cf415f82be35040b38da482bf05840af8d58805717c4222802a8ca3100c2f78c2902fe0e1c0d383df224e21046928429051e093a326c49d0b3e143a137c26f091d192616d8f6a8bd317a445946438242204a31dc5eb09da18822d7c3dd0b9a43dc2d78ec48c6f17e4318ced118520cba128c3a504a1155628281470aa9184e5d4800f1ecd16be0bf8003070d13662ea879d034e17e402784ff091a13647de84e9095d0d2e2018366853b1ec43c4834b0b5d00b613382cd1dea00b414e40d384ce02bc06991ae8c23131c0634605874206622f9c5ed106a101440945af8be6) (ReplayFast.packedGroup 6 0xd7c829896c86bf048c1af84cd1a1a28321afc06500b2058c2188d5c847b33b420183dd034a46141c58d0f047a0a3c18183cb01ca0e8a19dc1e11311096600c817f04b2075c0f0898906760d2c4b6433b932a254405185d9086210d42ee8539120a23ac21985bd0cf6128a155c501083109664f98687067504b62fd82aa822f17dc155405d8fb61f843fc401982fe0064284852b000a10c402e8d0319fa164423a8c650b7610d4218816302da1d6426d405d8b76178c3f7843500ba04b447b811680f3143c077854c803300644b680791366001412c8d2b13f20cee0f089e884b3259c0c0835e80f301e40bfc005134901e603c89b2822f0574287407983c220bc4c44039925a25448e480031e35006600281d7134900160bf80790072187408b8005003209644ff85cd21f2415405180ef0e7207a621a843303d105fe03c80390c3a00643a9855d02fe1584533855913d905fe03c80390c3a197453f855913ed01e601c80050cba01e48aa8a7e80f300e403c85e502fe096419d8387024a27521c3c005007201e40bf82590bca0cec09591c714990cee00c85c3000a10d42188539120a23e43a6850c82ff070400c87530ac22c7203cc039000a01e48aa8a1680f300e44d98005070e1d4c2528079098e045c2188e688073187431d85150676187408b80190ea6172c0bf855d0ac200e20bfc0050ad21e0489386c90bc6006421a84310866143447b88fd1206017447785390346126c091817f1411145630e80190b8218ec4ca433b8fde187400280190cba14544fb833b0eae17042ed47578cba00142d78a0f034643e4051861d022e10d4219890f11de12742edc63b14d5145632e80190b8606843f7861d022e001421a84330b96449c2b483010d921e0452080f90a2a23dc47e890d11de176c24d862109da29aa30ec8470009045e0028847022d09668aa8004822f137c08b405d886a10cc3f785e31219001600289888033001412c8a550b020964002805d14c2006452a425984b2187239cc63b14dd187602e915514f115e630785cd20aa069425284b90881017602e80050af229545c089e88b8f17347df457980ba17ac42389671336160403a433b8cba178c2f389f70b5e283a02ec33b227e017219dc05d0cba09644e581cf0ca2283202ec1a10fde197400284350866295452c85e300ba29442e2890f11de1604219883916e2188c36484df093507a62e081d1893a00cc287412d886a10c43ad40799e36133c03c405d8b020172002c1d1000a26544b081d512da04b42bc41d1800a07a44ca41bd882210fa028c5cb0c39001602885ef000a172c459405180a21734002917480a325b40e88966800b0144002833b142e07540de433b800a014419d817513fd0cee0288761000b00142e58b76800b0cec002858d0b8d0cee416871f0b9a17b42bb8005190616344e881d514260cec208875709721aea38fc831233d171e2e389fc80a301442c6871f02eb17342f785810b1a3e0c4a891c9241220e4180907d023a1d5c82484bb02e91c7e2bc875f136d15e60ed896680a316042c6855d00a215e438f89bb03b6276238fc1d103aa26da2bcc5c10fde001421a84330af223dc38f81a30bce243238fc899142515e62e084350af101460288a0c8b43168428746d992a23d7415645c783b62742028c1d500a115e6286846b8f023e0a028c58d139500168b2858100a217048b2858d000a07544e54051800a068c02885e7103a1fbc0e084970ea610d42188433121a147c47388e912aa46d42bc849d0936028c38f8b1d12a211ac2ae85c68af300140e0875309c62c72142c7810dc901460288579050a20e45c08f83230a1e0436486d90b9a29e439c911514fd1ce621a84330b82158424d80330a191b662f6918506ba199c2e681a5170204c43c4859d853a1ac42db850701ce47222bcc0050ea615c60e08b1c850b1d4c26f84e32396299a0dec58d13a9014602881d10009014600284970b8e01442c689b680a30754002c57912ce01440f5841113662544051805103d6103420483ed0b9617bc38e8497082a1d4c40e81bd000a0b7c1429209239225441f581a708620c146458f5d0e620cc4232902b092a16dc2a48e32850b48248e483eb034e10c40dd80fb072e119400a8495027a0c142db8d351c65001651d8a25146a138c36582e1093e23cc42d889f0e660a141b9837906ea07bc4df8005146506f602881eb081a25f440e82df03790e5e07d8138837b20e42598e4280a315e44ec83eb0b9a1c7420a86d9142e209c2b8918514060b7c0de83970b3a390c39c80508db317ac40e87ef0af227641f585cd08663b140778839195a44547c1861f141a283c3c0858d0b8234442f186d9137515e64b6857910321d8c0638f1b098e472a2bcc5790c233c6c4138611239515e64d985ef03b617140d0843508661fbc4b08edd130a15e44cf85e3119a0ad22bcc5cb0bde15e445947639032207450b85ef0b96187c3b0c58d03b627522e3c7610ec620e42e3912c8ec71d8c2f3839713651d8e1cb81a30ea610d421985cb03a227b44f989ff09c617043f7890d11d2126c36486cb13ba0fa48e8476183a227ba2b8c40f0ae11d7e0ed8960829b0c3c0a6475b8a3e241429c4759920a23e428747578bde17343104755907218823a9c5cb09e11d464e08a55231627a23a7c445114e))) (q (q (ReplayFast.packedGroup 6 0x2ccc1858ae7027610241c8836c88d7067c144441785122d9454c81e1168207742ca8ab48707025c40d881f16ce2d0417e8ae685132b3c1c18b4103b22d942e5917705110e0e5678097082e0e0c5b281d322de2ad220bcafd07be0a2456781a3012e0b6441d83a70a42447c1e383ed08022ccc5b48b1107061fbc1328b6503a62ad48f08951230a2c8c05186c91a310e0e89f8289959e068c04b8a9903aa073c0eb8b41156a2d9487c83dd01460e0c5b487ef07fa21042598afd224e1b24420809705b20c0488f8b2316660c341e990e315ce09941444383a21e17340d285ed094a17cc41a8b4d0ab212e42bc91a30b6d0a261788b1082eb172c41c8712812f025c8b38288812f0e0c5a0841716460f341448a9903aa076c1bd8acf156a07ac8e483ed081210340778b331622025c0288b6705be107c46b88b108d61aba028c5ef02ea014204bc38316820754567828903b62ad440c8096882f0c0414443af9cc2105c721438385120e0c42080950ad21f6c8b1438385122ad40098acf039e455c54c428996ca0a241c18b4103b2077c56780391569000e8e4800312a10e0e144840507062ad41ee8ec687070a245b281dd153220bc8a1428996ca0a245888383168207641d7437f86fe1d221c1c28916222d94200862707060e9c54c81d7075d189e55a81d3075f3c4c567428996ca0a245a081e11532077c55a81d9159e2da440f83fb0bbe1fbc8e4895123c203bc59183cd0c3a2bf413282db075e25440518b6916ce225c365825916ad0ebe1e680a323ca20dc8f386c900e633bc6f68781075d18760f08a9903be2ad48e4920912a207645678343815e0e5a144cb6516d20a2455a861d15fa20ec8a18d0f068518765b28b6905122ad44a880a30bb218745b3881b0bbe0a9c59183d30cf6225a30ecb650512187455a424d8bb2093230ec845228633b41a1ca9903ae2b3a144c5df034207740e98a99159e100c7658b2307aa0a245b3881b0c3a0d0c57e461d8de6099416e811f003e0c3406491f916650a2642281dd22862a62066c5f7019907be364833903de0a22300c823125603322edc00f0a0d033640987a9019916c641c809782ea025a1b0c8470c75004e2f7840307be210432880132379019e1b080e900cd16864148d2a8b2b100c2fc834b0e623b42298d1c901f625449048387016211ba033c06702a9147e3598952894704c4285449d8f421e043f44481908e447a21ac2fb108a332a017c4111fc220b401780c682ff13ac2404121824213a42a84005800a05fc0ee81df03a626244b0819f12d910ce18b853088631b140fe83e50f2a16942d186db0d9e14cc05683bf0efe203c38082e686bf1ed43d5829a856f20ec312429d87763fc214cc6fb02e5006637487fc800b001400c89a48367020c09a807d004d044e0d98113053a000c19780650b2900664b382b700320a644cd856d12c10a6615b801909460d7c1f585d9056e00644a88ee5133626242b588110a4245cc2d0883b074e263c03983ff08020a642d8814f1e1e194a1afc2b700320d7c251899b0ad611144c7435f8bb60adc00c84a312a2028c300860703b20d7c2ef87ef086a10c42198cfd0a3e24344aa88e9012212743d08c311411176e2ed89b28bcb1acc279847e8bb70adc19d45a9904604a48c2868d07d6208c094842f05d21af42d445b18862182473b459d828225442c2c0b1016e009a257c6630cc21b92223c44f1e550cee2fb85d9034a208c1ae918502621e243c8859c856f006415b855d07d633848c589d50ace040c53f42b78a120064343833b0ea2177c19d85b10aba040c1f58f4f0d92462c4e68565138a0adc4e384e5045607644df8f1313750ade15b84eb095e111c2c245b18dda462c4e8433b8d0e0cea081c3eb1e9e174c0d284fd0b62189c7d5920d0f56040a251c99f0abe266a0cbc099032e245401a802688eb201c40487a10de21d3a14ec5f509fa174c0d281c70a3a3e9c19640198032267c251829d02fe259c2ed85390bbe1fbc8e480ef12da068c0eb84750d0e272a2edc4a302fe26240f089608b430e9c2c844a38bb60a740bf85df0fde259c00c84a314b24724904918b01de29c423a81a3071a283a251c5a12392042407785df0fde128a2edc17f12ce00640ec899f0b4325b48fb91c9241203ec20c4591906e0ba42bf87b50f1915868c287d30dc914e62fa8063080614564a891c90006165a0f4c5d903d1136e6138418853b259c00c829c899b14140a38101209d0a7614e882313650a764d9835d230a199c14e899e85571e844118218803300644b341e98bee190a00cc005134a00641558995099a47240778109133646240f444cd8b7a13944d684cd131247044b944cd8bba10d421891c901de041408480fb1336143c47b89030a72048c0ec846512d906362c7818c898f48241cb438d880610fa1c3c40d07460712155c019070e0cac0bf85dd071a1fbc15591c901de128e0d1899b08eb10d421985bb0b410e3619591c901de05fc2ee84350862266c2dd850f11ee240c29c819f12da04ac4d98985071a0f1a1c3c005070e269212cd1c912a2482412c4387931200641afc1d9055747244a8920912da096605883968033258412c81250032276409389e5081228aa00cc17f04b20064092812706be07840918a05148a102483f404f8556013a1afc123024a) (ReplayFast.packedGroup 6 0x13f433045298a521ad421d466384ce1c8a269c48d09de134a291c6e30a4d0b1e2e88493092a0b1c18385228cc31e4c68d46518bfa194232fc1a9190900661f48791003103c60788ab3152e03cc59041bf87ce009c05a8105037d194627b83231d61190e1f38ec489b717643da84db0a1518de564856b159905361c4814c867f169484f4337867e1f0c19b43219cf60c84734462787e60fec4ed4605883214142648f2a8b530be4151425f8b4a141412f45a7889a1ed42ab44db8f561ef426d45198e8a35aa175c5a7014107ee13382eb03f5136e08086e483f70f9c0fd44d199563caa238c57f088a27220a0c14109b502d605780b4862b0c5467243a380be11c2197c44f1859040e2b98102852b17d42068ed10b2e051c1d140dd87321e1c3ca827122e60a547b14003800617f406e862d0cca048641d8ae11ee90376001812101ba32bc176840109a1048606e838307ce06ec7648297082e000c2bf85a903b22d1459f8b3d09ca17648e4895101f602bc19781210a32009c3fc87c311c516a62bf8297082e0f9c0dd8ec900062b2c5698acd09ca17648e4895101f602bc013832f0a32238c3da850a865f17f41978b1c8afb113c2ab432f89ee0cba28cc0270afe238c3e481208a2b13847a844db826e009a225cad303ae2a72168cac103ae2a2a0c8ca9503ae2b2a06ec2d1054e0372090c57d0895037616883e70006136c2f8883b0d0e17648e4895118f612cc8c2835d125602540c8850b00ba17dc7d6850501c61f0c09080dc89b745c4168444b804e01fc8e7432f8ad639e2168c003195e112c197800303b2207c1688ad4865f112c1978b4700060b44657444b800632bc1688297000632bc2bf841707ce06ec7648f79089607645668acb15aa2b0456984e5003608ac4ad86c91226461437291c912a23d443de80fb015e2b24471802688970a5c0018caf0afe105c1f381bb0ca22cec8e4895101f602bc013807f0282238c225819b0f9a12121cbc57f0c090b4620b91c912a203ec05780270282020e3d885a91859000e2fa80830006103428a8ed08007020c29c8083072e000c40c84db03c2207c1688a9e89b7206419782d1168d0cbe40d82971689000e1cb808300060784545832f09b600e454f44db89b62a341f891fb151e0f341ba8297153a0b7c46c801a82270f9c2e985730e5a044c7624003800600e45a34003865e1ffc001432f8bea3b440e383c101ca041a001c3e7034e035c26d832f0bb20a5c0018c7b0ca2141459d84c90af63caa23ac4f308e9052e2668c2708ca10640a5832d059e039226dc4cd09b50e5e041841701d901962bf841723ee04f461685191f8601942d2802701321cb2076c3ad077e47dc09e80d102720e5c07644698036139403740839e26189c6628dbf027a0854313857f0752066c0448083173a11a431b865103be2a9c55d8ab91566207c2ef86428ca32c245a38b45167e177c40d86438036139c7a28f508c6f0eb41df813d01fe1192234c13d0afe0ea40cd80830d6a0be42bf91f7027a17d406881390a0a16d4428855308d2133c3b5462796fe0cd430ecaa303ba2a1a112c3a7239203ec2ec8f070d2608942c24601809643ac37286390df117de00b800b023917ce3788caa868317641a0423da412176482a883b0d0e0a9c11e8c7b01c6414a2f6c5f9216210e22d0c8011cfd15e641c863a8ab30fa46564173906e05ca28fc83707d21b8c13e892b0f121cfa150c2a106ba1b943a1873a82e7147c3b340ad8e0e2484788813102e60edc3d480ad05ce348a265c92b015912e607786ae895f02b426544a58dda1b62251c2d90ed102d605a802689131a643e886d286874724082834312a111be2fb8600868311bc20783eb034a3224411834106ba46143c487910f72117c1e28f3b00960c647ae854c86830fac411835d196a10bc3c4834086770fac670833a88df208c495850b03220d0622f87af099500161a08004870f17641c2c823094508163bc80eb0a0d07e61f4840d034a099c79b80d301b6073432f8365016a0b5c2a68149007e12bc3c886e90cd9040637486d7053502ee1c281f9061e1a2405d8a6d040a09a40808026835f17ec20886008267103413383e7082e04cc1c383a308de30ec7684133826603ec0d7446b880621148e1443587b60bdc664441787ce1dea1c1c3a71dfd0db6379801e864f10fc275808509110b162468f430bee46842db420387c2069c187813b081247e444984b50cd501261d3840310c620bc2fd82c5109e3e34066843f0092080a004c6b50fc900160028008851b234c0a8428987b610d20f3c3e70c6d039624a8c38812f101441791a880a30a240288b69125a3c6c0018ab50c222d9404b81df1681025e1448097033e2a6204bc05116d20a240ee81e1156a16845a04051851203940ba828901ca004c5a08051012e2a640ed8ab5107212ca028c28901ca05d414480131682025c54c81db156a01440f381ea81cb2d9419380e50c3a2d02072c46b064e2d9414481a7012e2a640ee81e1156a2d048e489510bb24824201828d01ca10e2193cb650512025c20b846b1682077c55a91e116460c9c1ba8b3323f2118c398827f06090c9e2358b4103be2ad48e480ef23c22c8c57e83cf07e60e0c144809705b2107c46a88d71d9a22c404887a1064e1e041508d1e864f0f3c14486af064e)) (q (ReplayFast.packedGroup 6 0x2f6c2b385dd004216f40aa83c90c1a246c47c823284d300840f481d71dc1093e0938125158908ce1f58823195a0d743c081d70d4505560568020804b17ec2088c29125a3c6c0d383df004a0f1c04f824e81d303a40eb8021046636fa074c021002209a48a083db080a075c0ee8aa1034e17ec4968c2902aa03a41e588291f3e2a8a134c021228200840eb81dd18ee2a82119c039158d051620883e110461e540fe892b0dae1342057c4110bf618c2010c1e10041001e371800680f30c3c20481a719ca09a41f08893028900b60518078804300845a3802d015e00440108c5703ae2bd45638b4509ca1b2c31781f99e262c2206ac28119e100b605784a5005902be008802100a2075c2b38c57005a0a5c05740cf83f6033c11940af8b7a2b1c5a284e50c1a246476682b500362cac0fc8b08800f0bbc133840907ce0694375829f015e001c1e582cd01aa1d220f3c40903cd05ce2048240805b36fc010c02d004205cc76d840306fd00860b980211db509062ec92090bda47220b9c1dd157500b60b9801100a2075c2b3802d0b2a075c25285df15a62afc27286cb0c5e15b4560402d8bb20044028824d2412472401684030bd900b61ee85df0b7a2b4c272860d12323b3415a801b158a2b041ff8267005a0b0c21b42078f4614ea0b9c011008e069c20186c3040e0f7c0ee857b09be139455c85f91e2620fc1208c290b2e3b442148479079614cc147809f02e515ee0ee83df0ace177c2de860d12323b3415a844315550bee1ef8442840f0bec10384e503ba2ae2103c2fb0d86159c2ef85bd0c1a246476682b503ba2ae4555801b040e15ea17dc2fb07b6011c20191288d8700440284207871e3bfa0a2c3890f2a081c646835b028a42ca35cd2091f5e4722351cbc519e62f62347c6db0d9e0d6a345c83b192d1a0e0ee8ab08cfb18145a242f385e6208440d8b9485e72e5c40f8b92818b0bcc062457d879e0f34578401180223c4c2be46618cbe31ea324cad5103e2b1a30ecad510362b4a175c3eb0bb2254490491c9195a0baa10fc2f30e0a087a302c81f10422dba2f2c81f1559167657a881f160515f60018011195e011c2b6c40106ff1a1c3c3837e85ab075c16a881f10422fb216acbdd10362f7a168c1dd03ae2e9a008c01105aa0b422b0c5611706074c5bc456183ba075c5d045398d960c4e27284a1113a4632168c2d10022064454a81dd0a722ac2168c31300220b4454585390af512862de891311e21282189c561062600422b0c561002215b454f80110ac215b42be881b153915f62ef800315120ca454e456d83ba075c2b680630192000c55c8aa515761bcc40d826505ba177c00f432989ca0ca22b6c5bd174a2e9c272801b1036177c4ad89130c1a15b43438ba28af7077455345618022211400184a519d618722adc1dd1545155e2ef806f100515461fd87ef19bd14ce04f8ec10d45147e34788648a3b0efc10544e98f120a6a189c83b062511162728a9c859f111434540a1859e028205dc3e7017508f60cf823c84033f7410044cb9046132a1a0c69b0681135e1d48f0a857b0b7415e4137826e1672169c3f905a51356402851e815b20940564431904610c2219c7ad0865025e1ec80968467099c1194381880e0e02268c8230a6508b63f7822c83c70e4c0f142d3824e0b4a156c6ed055911ce33b86f488af0fa437187fc87930f240eb8dbf00722f5c2728bdc87932e442728b928253208c094435f84ca083a18bc3cf0c910c4e2f881030bb24724904918506ba325c08e8faf0cce1e24282865f09261ac41af87e68023000c6df8011020617644a891c924120bae64b8f5d0239083e1eb81a1061a19f20a3cc5310363152083cb5b16ba1bcc586407b9da20f04175851c807b083c01f803d0a9900460a3857b088a17946578147088a15ec00885f1034e01ec083855b0aae193c2cb85a50f7a0efc1db8c8d0c09041e03d80d1020e36fa03dc1a7028e11142bd80110be2000c2fe84d506263c6c76883bf076e0f043ca807b03e6323419c832d109a12548d787e90cb2030c0da87b50a9615f2189c4450af617c42ad864f09a216943de84731ec9051e657814700060f220a3c147034e15820a3c0030792051c82142019f6613a20a3c837034e15240a384c90bb236fa0a3c5450a92113422781a700220c5c2fe84f70646208c6df83130be2000c3cd85d90afa16dc22b849508fa08045c28ad91c8d004600183c9195e00442bd9043028e198463d8dbe80f7208c3e487d50d06154432c85a51f6601ec3fe40118022000c2fe883709ee36fc0d2873109ad15862fe883709ee000c6df84d78bb2208c41b85f109aa135c80a85610f7215f2345c57b0bc9155e3e487e10aad1a0e3e487e1114d0f263988dbe8023000c6df801106ff1c2c4a84317800620dc182400784ce001a000c00106fe0f22176c3f907f62c1a12fc6bd0d061d0438d40558aae15447e484fd04bd001e1138317000e0f2a016c2ed00aa089c016437f8d92288a18bc31704520dfa2e8c5d11f5519b62d18fde89ab17c426b84d5114e124c3458f908b6716cc33646998c72190435c42c383520b0a344cf0f1f4a155a33dc3a5181515f6361871a80c33eb4030857c8cdb336c1e540a1804e02d405040e584d203922adc55b0f8e154a335c81918fd0e5e09e91f7096a0e5a2b9c5730cc3) (ReplayFast.packedGroup 6 0x2cfa00fc01f03fb206c5a2401f8c960fec57a8b45035e2cf400f83e50f2a1c320f7c0fd168e080407e82e50fde0fec179880510320e840d08af507ae09941cb879503fa2cf463986c901562cec270849f11d223cc464889f03dd0bce07e820105ca201407e883715ea06b41f2891f01862cf40558d7e85cb067c8f08aac840303f41008819030203f41728201073a2dd450c82f2873b03f410083970229080611d8a91168e051c2ea89e118c6164c00fc6c90c96177c5a28af50de60994317801f09be03242fc8200872f20641d942e5835a08ec6df42038f0220ec3fc41f3904231220dec55f1dd906be2ef86f30d9646b2074c2db01d103f61d781df01fa2c148f08aa681fb077c1d780fd155200e48e4918b24122ca407d8b21103e31bc07684651632014409181458f460ad4483823681fb0fc40ef91e1005203f40018203100a318c0a2805115562ae41348ab1157617743d182df0de613942ab873d0abe1b243cf8ab281fb47841f281df082a17f455282db01fa2aec2188823060a2ae463c8821037903f61cb8051103e1e548f083a103be10542fc8edd15561e8c15a895716fe21541ce81ed05ca07cc55980fd035d0f260f68498837b06f42728ab0837b1e541f283a11046031c63c81fd1c92405c39584f68217042c0de43bf96c60ad459843af882a0efc41081e11b7e0ebc54589510bb200e40518593153e1b242ef861b045625542728909152a475c7648a88877f10540f08dbf075e286454e43b38baa325a0d7c1af046d0ebe0f08a8c813f069c20880c704323c6c04f892c86c70c341fa8cf11e790b4e0ce85430fd90a16007800b02b1027e04f836282a301a40a8402d805a15bc1424211872a0842105c5e305a61e8c093820a82d30f7c3c3879502d10e1e2a88954870b0f5c8dd437f85ba46aa168c2d105350d662ea868a840340241008fbc84df103c4118cb5058610bc1dc835908be09bc14d435990461e247a342c38c7e1c54257402d8b820b0c2b783590b3e00b21acc4e3093500f61f585d9232600f20f7c30b07660f940f787f686a30c4435743158f02479a188c26505b622d4458889b11ae0a1c3978316801320dc00442bb872a149c3478ca0845b229411682ba85df0fcc68a4131904604c2175c0ef0da10406411810085af102c79990b30a3e205a16ac12303350b0e271849e853311dc67082c9076e405c1a8413199061ecc79d83950b56168c38a870f08660a6c3c88cb30fe9040649583e9026211bc1c283bf020210b427487f68203169436b81010fe6132c3bf419195360644423913b05310a7e2e691c4853345ec34382991082172c1ef85eb237a017404a82f7150d0a662b491270cce1ee437786bd224e15a43c486b1002621042e583df0bd613c48de805d029e10a465b83c30b6e141c00b8d2708a632aa117d0f90ad2449c33388410b960f7c19887b90dde026c04e86470d7a08ba103c265075500ce0198512835f048c2324191953645ec54a8a911536064454e829f1e262a2c14f8f13040e0fc40d785cb07d220e427887fb153e445414c86c9103a1bcc02885e30e790a7e5488a9d053e2a7c40e8c2b0b9a17ac8b488390966187c3ed83ae853f0e1c615419195360b0c54e8a9515220a7c2d88839018606443088f13153e0c1440e8d7485872a6c1618c2a859b172c16642d1880e086c1c9835b19b104be1dd826d06610016002812e859b4454009422f845e16bc88790f9034a17ac2db807508823d7443385410a0d08be0d28401085610a464586ff045e0b5a142c5c10d920a1428b42c390720baa14fc2e115110a662718a92846b099c2038314840f2a2c16f8a9083232a0c0558a8882ab17ec208892d18520c420a3c155022a00e40c8411580422d7411a80210022177c14c8147053e07840ee8c5118962ef42b38555040e472461f84fb022a313a14fc021053207840ee81d7177a05cc5eb4147903e051a14cc02105321a0c120c40304810a6611a802100220bec14f82991036075c5f242998bbe00840eb82990ac10a7e0eb8be285332f3c15a8555024e1e8c4ab8bc710aa0ed45178be0840f0ad40938206846b055441b829705d506460108190838b255c42a8a2e82ab0084341402583fa1e541f2880507361e1c675851c80430784010881902aa08d401281c51a560a3e5a2827190362d1a0e2cdbf004b08d40d381550042206420183df004a221c687918506ba47244a892090cce3ea437781c50d820f2c1ac804a804b00441388235004a0a06201846e84e3055401081dd04d32aec40d8ab8846b08d402381e9195d08d676d802102aa09c416a8021002208d42de881b10320d743c083eb03ae0a9c3438bc917ce33cc47b88b9223e0b4c134423583ae08d2138c02102aa075c168881b03ba2e92134cbd110362f4a11acbe910362faa119c3d9223d07c60938125179905560aa84a503e1082e45f8a2e83e3011c6df840307be02fc2ad400987ca1e540fe8389061e1b6c367820b06b600220b4c51d04e10556010881902aa077411a82971559055601088190bfa1b8c8c2866481771ecc05d81f102d2147c350402183c20082074c2df175902be14c882504f609f42d1892b09961e244078701053501c61f380ae804300842fe80e900e2055401c863c82ab0044012802080e300841348071191209a4038801103ae)))) (q (q (q (ReplayFast.packedGroup 6 0x4340378107018603a402481230b1202ac30388371b0d048e0ef8b3c821f03a408781ee821b01bc083804902d22aec103840315622aa42708aaf0bf231bc1c685870b2e2aac086808502460c340ce83731945081e083806f157603a4024816915622aa427083d3155e1acc55688370f260b2415d88e506e63c4c5558ad905dd01be074820703da01bc103826d83be2bd211ec6870091081e0248687040d085659783971619081e0378107018603a402481df167a02ac2c488371b0e36042b284f3173901be024868701d22aec0148049106e1e4c15d806f0aca2abc4728b7e83db451417e8ad6821f451417e8aec820f01242dc80e98092462c2fc804f0bba01247898edd003e08540d083d5047a041c0748b01162a0e5c59b40e99e26007c2fc8edd0092043c5778af301d21a1c57a410f89ca3c4c2fc8edd05da142408786cb03be07b4584410795f2041c5868207165d08f634381ee842b2aec55c8aa515620ca455341ed8bba18bc0d741b983be2caa0cbc0890d6e09747878484809f012424685f90b9e069c3c985b7032e1404027843f027206e41db84d883733b441db83c11e9e12b42484197821a1c82074c3cd025a077c07440538aca014a05dc3cd025901260248039017505fe298840d034e47242ec846307d603ec198826d07961ddc1508600819b003c0828197037102ee02480bb0e6247dc4a883eb0bb20cc404e8c8b239203ec9048f13034e05a42fc8465047208f487781850306479c3dc8fb9234232ac7ed8f350fd102ee12c804880ff099416d83cd06ea0c4418b86af11ae1e0448487990dc90126024807f03be033203fcab3009307b410a807f1e2601240ef8051033e157c57a8b3d16121bf405d8b4480933c4c00f81ed02fe20cc024417f925a048c10a886302fd07b60b481ed15f62acc0d081df16422cfc19a80511e260aaa0f6c07f03da067c0ef816903de2bd458d8b3d0fde17e47898edd16122cac313835e83db07b40cf8aac83db01fc0b4841503de2aa45588aa50afa1fbc1f98f13154e099416d81ed18de2aac1868375025a0c5c02888d5106e47dc09e88a10566232466380c9069e0ae2193c2db025b0dd4177407f805201fa066c19f167d01fe18e807f03be03342ae833d15f62cfc201833500a215945a5812d0d660c9a096cb6302d22c840d0812c867b17fc2ae81df034205a42af856b00a247ec1d68335119e2cac1f681ef15ea2c6c5ce8b09061a15441eb811f12aa11d45a242ab961e31bc5b18b31070e0efa066c0cd03f3175437084ef0761033603f81df034205a40668afb16422d8c59f812d96c20cd40288f1318de2c3c34f8b30819b31bc03f80cd03be06840b481ef15ea2c6c5a285df07ae04b402891fb119e2cac33f8b08825b177c0b48b1b0baa13ec1ce861b03f101fe559807f042a218c096423795722a945538aab05ba0fd47dd412d925a048c0b4812d155205fe028833d055608dc48588c111b62ab203fcab3033e01fa066c3350806069c0b485d507be3c4c2fc838d091a3bc42db800d0a0e033432390cc80ff0d1c028807f075e0eb203fc34700a247dc06880d7091a233c3258305027a47ec2fa85d50cbe15fc1b3856b173a01fc0bf4367867a15fc3448e4f19ce38446e58e2f069e1f24726434783de0d1c637855f00de0cf426f82b50f46255c42a823702461b841b383af876e277a1a3c4fb0abe14ac0f785df0bf23c4c76e83050c9601bc19e84df056a1e8c4ab8855046e14dc2ea8123087a410c2cb82bf076e3f74874894f068e0174726439d92aa256c43b920312263474245860d0146137c25843978aa2252a189ca9703ae2b320b4c31b02d20c4c1cb439986360e5e1008f13195d0c4e8f0831280df1774037833c862705a418d83131a610d9e3368596867b2cac0ef8aaa83df2aec0ef8b4682d30c6c0b482011e2605a40f74337802e1c6421b848d23b90c6665d873c82d30c6c18983990bfa45cc3ca816910760d647c29195048a23941238b1d09ee47b2189cf13003d0516095814485e702240cd42e58bba0142171c48d086e11342f8814909b90b5e275848681031f84340406d843a020403640239c9e008c7284291888a2a5211ec5d904721b92100c01f03de32ba0fecc61028a2a3a0f7c2a7008d07b61348ab9154a043c55d41b796b6206c5ae40cb85c6032a07ec6b50fd902ee1eb86cb01560c4a04bcb05012e007c05d82a701f906be3438b0e82ab2c2440f8b1681fb2b040e98aa6817702ec0ec81d323c22eba05dcbc303be47845cc4097803e025c5e081d71715025e00f809701762dec0e982a716e502ee1ac8146801320140044097803e32ba037c06f0569007e00f80fd012e067c5844097803e2c1405d801f012e0d6408a8a8a812f025c05dc01f01fa2c2200fc0bb003e03f40cf8b1a8217310c40d8c44819b1df418c40bb81fa007c58d80bb0d0e08f400e8c7a81772a340ee8aa8803f02ec00f841107420f943ca8823019a1fdc334810b067902ee00f8097003e17ec20881a71b7e3c6c4968c2907c60d9c068801108fa06dc0d780bb184e07b4254829102aa131419b87d5043106be2fd86451eba1d2c1c487b305ad043e16e81ae803f08040cf820101fa07bc5a381fd003e000c02883e10bbe0e8417285bf168a006c4ad89130f2a318c4368b3d09ca18342af81ed021e) (ReplayFast.packedGroup 6 0x216c1e68090821b0a440c84109835208d2074c1a70cc5031e41d82cc812f0c6c100404982b60452010c497004100ae0ad8146801b00ac343804915f6031c015800d23820e9c0838591182e025a063c02b001a01240b480c7012e15ac57b400d809200340e98aa4801b003455f8049805603a418483dd009200340b4883b12a214848b98443230a028c1f6840105b21b245668b2116c606bc59881a307a61fbc1328d1681d301240068acd03a62aca042c4950cb10126024802b01d20214083c83f230a0e9c0c6858f0d660ba48a186910eba11fa042c08501d103fe0f48b2881d301240158169018f031c41d858f074e0f7c2908443029e10040448f010d6e3b0c169825d190e3e92063c83b0b1e0e9c1ef803d2386110c0a78401032d012600680490ad62c72024c049012f00ac006883b241225448b99185012e09fc8e087270eba322c04791ed1639025e015883b06ba47240b4803d07ba0e9c006814f044a19440c787d7018d0126024808580560e9c00691951ee90126024802b10763a42024c02b22e615fc0158049001a021404b83a70afe20ec1ef85bb0bfa2c740288443078e177427d80e90c1a246c47c80ff0f02143207fc7f9147a398a074c4e716de2b4c0a28b36818f148458e883b074e09747738518812f00ac00681690bfa091c122883b07be0e9c58e844323da031c36e84f680ff2b0c027c1d3155101262dd802b02d20f7c41d804f009210ac7278401012e0b745934049805620ec32886930c820f7c1d3800d02d20b6407483570cf61aac3d787b50f6e253c75b807f00923af43928c4681d305a456d407f8cf61aac3da86911d6e012422c8ea6809f05a4006857f00560f7c1d383c700fe2b0a024cf7b012e183448c8ecd0092013c1eb8b2716521a1458c40c7848a150c8f1828503290216015883b07be0e9c0a7407f8886074c027cbb9176a2edc0a28bb2808313dc32b402b8056010457a402b801a013c4a880a3239203bc03f804123162cfc0748b1d005611c456f402b809e25442ec83eb00560cc404d8c8b0e62028c8e480fb01de462c0b4803d00fe01040d2800d00a22b1c59f80e90abe2c742c78085168a20dc3598d9903862b7c6f483a9011209741b28158810b0034027895101464724077807f0082462c0b48ac7167e03a458e858f09f6157c58d83d30bba16f401586cb09ca14e4250860d1612256c48d808511f22d1c56f8511064a0ea435b849c80ff01040158b3c808301fc006804080ff076403f80c701fe15fc027800d231647244a88acd01de028c0748b1d020e2af40448d20820f254405191c90286060c562859107de0dd456986cb09ca1ccc46b88eb093d03fe0068169158503a62de84e10ad603a448d860d0b3616640e840e991d623e432640c783b200ac0068aca810b176441183eb0ff21e443c481a50d3604c420782c3078a18048e4407f810a01fa048c3ef0d51021619d804e80ff0214028800d03b22b342af84fb00562b2c56a8eeb1ef6013c8e4895101de028c03f8ad323ca0ba48f386c90d4e1e0428888f711fa23e4766889b12361c0c04882b523ae14543d08ac515822c741148f1e80ff157c272807f0c1902168c5804e80ff246c47c84fb0abe143a036cc2d089e1614781402b801a00ac57a804183b22afa015c02b04fe013a015c02b02d2021458d83d3168a17840d1804f2392254401e80fb0b0a01b41828b0900fe146c595830d023e0102036c04f12a2472407d8585005602148c58b3f02d21234036803d168a17840068d2f018e2c74273821d00fa462c59f85bb239203bc2b58f511236247447c88570a221e041ae83a904ba095c16c8488818f1adc1d487c0810b00340158ac680ff0034697406d89f213ec87785f100a100ae0ec800d00562b0418281691586013c2fe91c912a200f407780fb0146161403f8ac50a360112015c00d03b22b4c170816915860f3c0278ca70bae06948c591c912a200f407d80b10b0a03640638085084a34bc10e80e909ce2c74224802b00da0144162813f15aa04b456240e992a2472407d858500fa07648c58acd0b7603a47a8860d163a157422486b705ad03a6170891d10ae0fac1d4842f09120972042c00d009e329c4a891c901f6161406380d9091a07648c58acd0b760fac0b484df09d612b458e86370e1a3d443c08d2f010a246a063c2e5066e3de2042c21d01de2b3456188b111f21abc2888ac509f20e4436f90ef09861ca2027c00d1a6101265e48bcb0036025a020c31d168d008e882886b0709003611e800d0dfa013c00684110092008c26f83230b0e01040848f1b201610fc7e98869042e0672020c04f01860124011832302d200342088f1b01ae03441838587087e135c042804080df1e4c39040238092003402785fd1e260c143258022808314946f280408047162420885fb10460a6406382191c9234a43e6870909ed00360d38049001a01442ba84fd0bea04f42a98fd90d22111c27e8575058e1742006c06f0092041c8058c8b03760ee407f83b70212174c19580e90bf23c4c21c8ed1001a00d42c484ab0e420ea43ec878b0f2e1f543e18ad905fe115401184c10ed901be074806f154a07b4136406f821e04340d0806f020e030c074804902d2048c10380ab0b1221143038d86840f2c7c20183a7228a211417a82fd18b608541dc82108247)) (q (ReplayFast.packedGroup 6 0x157c2d187810a223b7447b8c250371006e0108025035a00740f7800d000601442df8b450036255447c802b167a33447798b3f0f0203e40de402b804200940d6801d03de2d14379801b12b6244c4ab88bd07f600341f485fd0c5a0f5400180510bba16fc0d084e50c1a15742af85650bf22cfc5ce8edd1e9e06e4364830d0f460eac89a8b7f05520ea404482d506a9001e2ec8457000e012c074402582120094024801d00aa32c441f802b150608340064055821200945568049803a043c01080550092018c0568a9080c70074099800c80ab0154070805080ab012400f801d00aa2cac2aa809f152101560b98049803a027c65740258212009402a80ef008e3c4c077804715062ae400e8aa7003e006c3798959114a0124555855500a2000c03180c9046d012655c8aa700362564452895511f203bc023801f00422a0c02485d5080600a48fd8051016e17e40598ed1154a032415e40ef803a00340778435154503be17d8aab003a0034001805115420514684405582122ab4012c1070482042c225811500a2000c17d8025003a05a402a8010804b00740b491c901de254405185df004a2b0c5608a85158a2afc00d8377061a0f4c44b89550d9222c433786e4804b00740b485df0346075c0128a8d15162a3c1e9867e822b042c00e81151d9205a417d811703ae2a3c0a286870625045e00e8ac3150a155456241158a560074015868705f607f454b41078bb2008408a8caf152201241cc811700a217d4083848d0cc1045e00e811515220e6458d8caf0aaa05cc5954115968a177c00e800d1e2e3b240018b3f1dd62cf4028855f09ca183448c8ecd00360ad458480d91655043e126883f001a023a084c02115762d1c0858a9f02120122085c01d22e20032084c1d706962b5205bc3df15062acc1018cf280ab17c424683dd0802175c0d28693107632d42db865f0c821ed438b844d05c616cc1a280b70582015402e8426820f15cc02840ff906e023a06cc5d9003a003400cc01901a6176413383e7034a101c0848f3719ca06fc0a4822701b21ca2065c4ef0bf2069c15f844f09a6175c246865f089a16dc2c28503019503b609d86a481c309fc00840ad84fe012204fc2970019008619d80211b7e0074087404f803a0d0c0064011803a0044001800c804346740104025803a00345444021905220cc010802b01c204b2010c021020200740b4800d1519008601081e9004a0c7c5414025863620a41ef80250502027a012c1ad080a050a010c1170055007640c801d0042009402780ad18fe07cc08540ad804203b4027c025009e007440c80ff104202b46958c89179103fe0278021003a20640568d2b19122f12056c81902ae008400e801f1a610096056802514320084076c01d009e1924373801e809f03b402780210c0a0a3a076c04f038200840768c891a6103b6010801d164e208458d409b8d4e128a027c0ad038200840128a191a610096010801d1636207c5944021809e04c401080251032060430e404f80420094153813103a609a2010c04f004a00745938ac31036007c594819f04de0082027c04f003a0094593881b01fd009640c80251962008400e91c115b5013e00e804e804300745468021163d00ce07d81a70bf2119426380ed013a08e200ec147006600744108270808b1aac1d4822306b606541b7818904b90076019801d028e19f2019c107103200cc00e8147008a026c1c581d70c39041e019801d028e09a40ee8044813700740a38aeb10362bb2022c01d028e2a7440d8a9e80670f7c00e8147063620641d38687033e187402286090c16074c8a1842904d212cc200835d230a47244a8803d06061e0436480ef0146089401981b6808b00740a38b6110362d8a00ec819029e023c0a782e906360a5c40c82af0e6200742fe809b02fe087c022409b829e051c00e918b031a254405191c91032098404d91850d920d743c482af07d6069418d81af01de1e0430586030c12206432481d9167a041c2098c9c820f14a408a8050803b053c40c801d011f065c130401d829e0f7440c860b028e43d48a18ceb074e11ac8c282612412041c17487270b221d7400a801d011e2c74028815906422af43488aed15ba04ac3d18de0829f07440a381c303de1fbc6df8d310c06182440c818f0b3a06841ea800309aa0fa413e86e304f6148c02881550f02168c0c68edd01f213ec0a7851111ee240466e887d04c606c45bf80a30b5107460e186e7028e070c0c781ef103e07e459e80ab034209cc06183d30fde36fc69886030c12055413283fb0bf23b740a7820f19ba2cfc43a88950a4e1e4c2c481b10d92442c6c241c3828e07e40248819038633ac54341c3903233ac0cf8f7483770e541ad8674835f47242fc82612412254407d809d01da44ca066d1f701da04f4066419d817a2efa0cbc01d055906561ca835b0fd5063e2f28aba831b2cfc40f8b62829f2ce440f8b2a828f20640ab80ad1032051c41081d903be2b4c6958ab8828f04c40568819168a2c2419d831d020234c46df8aad167a2bd40378023167d01be080831d053201bc0c1892c8263040409841438a42011a098c81902ae02b4096c3df2246202c181412395820764584411f86ea047a019c033093d047e1e689512392028c0778350822b13ec28881f511f9025e04b801f16f9043e080800c8123) (ReplayFast.packedGroup 6 0x3860e08f6d168a03b454e80e1063600f2077c3dd090103b607681d5168903b6072805101c21a1c04b884122aa2dbc1ef8b610416447c59b40e58cba025a070cb270602025a06cc5ef01ab172c3aa40d390724452065c3011702047205cc5ef1072172c3108577072601741db81cb09761aea027c5e3038a45f2026c04d05ea02e402784210035013e027840116a502e641d83d9009e418205bc3d7232e0a1a027c2f508460e6c00d404d809e01341788028809b0bc402680c715810136420863b0bd6449c2b4866705ee0bf417886ef237a013455381cf0b1a2a2a026c5eb237a124c32385cb224e21041ef81a521f21bfc02685b71eba14f435f40b58116366c33940b3801a207404b40b18022075403240ad815a00a41288046815b254405185d90132007c1868241010a0fdc0d1804719aa01fc1e98811107633ac1d286c9012e0f1c1bf87ef00190286417801a813f019404c801f0aaa003204ec4b70b6d026e400867701361e94319862b183e11ca04dc6771282244449989290c5211ca001c003032102660018b34812f000c5b5409180062d62044c00316bd02160018ad08107000c626407f80062bfa03ec003171101b60018ab680cb000c54d406380062d3a030c8392201015604c80b88043172c010405380062d0c59a8375164901161ad80ec8083017c229403d80060074028857f008a17641f5803d0bd22c94020813700a50106001801d00a215fc2ec85e900aa2db48e48aff00c22dac40e82e1019a2b442f383eb16b21cc419886cb010a0a0c3788b13236a01044ae8091166901862bf859105d2060c2d340558252020c411813723b22342029c5a7085e04dc2eb857f0be212342d3865f069a1ef43f8806c8097000c5a18aff05b62c4a022c01d00a2136c00e8051008a105c06985b502820cbc0134045803a014426d801d00a20194022857f00c22542022c01d00a2105c2bf83e701ca0504616828b067e3b14227810501f6028200ed1e1003244bc41c801980062c9400c8c95003900ce1d480fc80330044019801d0032012c0bf800315a22cd4022812b0f46479c46d87811176472445884b8809700640088033003a04cc26a804580062b4459a8b6b061a0dd40958678803300cc00885e3003a006401e8041072a101c2ec81a50dda20dc8f391e505d21e443c486cf0e0a08a435387b703760654394836f0d2e14fc264404180062bfc1f98b6b103a0b84574800312a20e5420381350436194c5a78041016216140d9813f03c63b5a020c00315fe17645ac8731025e1b2c27183188033006400e4033800600741a08b6c8033176400c40219072142a00ed179003a478400fc0031649007600e8175004200742ec91c923162544904801f003a14ac022825912a20fac2ec8331013a1bfc8fc8c8b239203ec904918b034a17e401984650b6e1b9479781852342141c3dc87e91fba30f4020404586860072010c0390039007e01991e6803b000c0228021003e105418d8b130e3e20f44a891c9230a0a4c00e4045808a226401040458006008400f831b15a2068c0258b6d0fde479c8f2883705d20a5c3c886cf007a2bfc0228b3502561e8c1ba8362808b000c0228ae88097000c36a882515fe0d743c0888d023e2cd2010c02122f200a60018b12804345e4001801f00522b4400185e30fde0fc42ec83cd03462dac40e82df0c3602ec4aa895d12a2472459a885b014603ec1ca8f6b15d2008457f80b5027e0884025836f0f6e142a025c395027e088403e91e88053000c19d8b6c803f007c0258028809f000c5fd404b971e01268e0804780062ba2015c83b003500a600f9131003e0096001831b056d008648480d4803b20f48c286cf06ba199c1f581a50b1a0ba43c486a7032a007200fd179002100768758f708037000c312401180062d0a006cb6d0007003400d81e103b210546df8a85003e01440018a8b24120a52001c01b03c2003400e84151b7e007c028801107322a340ec8a8523f62a3c1ba80030afa2a240108a9f2112099418b88d50d0a092c54e86f10195007e00d800d03c207645428f130036078400681d9012e0f345458021153e2a1420a8dbf003a007c544832702e62a3a00fc01b082a00346df83eb03c2008454f85df1d920a5c54a8a9d021a16f4015822b0abe1b247a78a96801b006c006801f082a1b9a006c01b003a0034001805103b2007c0998f17159a157c0108ad51d922b2c77585dd008e2b4c272860d12323b3415a80d91589007e0128049003e006c00e800d000601440ef804b009e1b8c41b827b125609f42d187891dba2aac1358455013602ea012c049003e006c00e800d000601440ef84150096013c0148aa715720b7c01280bb173a2aac2c7813b072a0bcc5bf404f809e0122025c049003a003400d81df00420d0c55d404980360074006800300a217740ec8415004217f4316812315aa3c5c7648eeb159a2b2c2af802b15a6011e00d801d001a10542fe82970c5900ae00e8468804b177400e80528037009400d81dd035a36fc023840307be20ec21483a5150d006e012801d001a006c015801d001a06b42fe801f0c5a037403f401b803a003400d802b870600940d686e68037009400d819f003a00340d681208037009400e800d000601442df81ad004217f40f7862d1612006c2918837167e09ec13e80f909f6))) (q (q (ReplayFast.packedGroup 6 0xfcc0318023007a2354766880900a61bc40148005039a036c07480670e5101c60378039004501be012802300de0042036c0250022008c01e806500da01c403180250022008c01e8077013e044c028407780c6079c0114071804601c4031c0250022018c011806f807a1952031cf1300fe00940088023007a0194014800900c601b60ea808480c7008c0128011003e00f4032837b062e2354766809700a600e400640538c3646dc022c0bf0109009617d80248027004c029857117aa020c0ba8013008a061a009c01300c50116022806280a7018c58e817500c62c7420a85b1030d013600480b28097459c001404983b6000a022c5b11639007669f8dad08ce36c200cc08b02ca02d2004c0090e3a45ec0194009a2f60bec41b800905d21a9c07f801d08760142004c62d001218f41ca86cf0db6102409d80450dee0b9c111804680134794004915b004500268f2883700121fec2e580228013006441b805300921e4414d8009009a1d9c8f2804b07720edc1ef806d09ea18f2036c35b072a06ec1b5822305fd006603685cb003101b60048837053a1fea026c83700a6012c35686a70d6a0a6c17d804c80a71e2421985a50fe9013638882fe809720dc00487690d6a011c00488370ed21a9c35685cb05961fec3c487d707760a6c36385ad0c3d00268bd80090d6a011a004c00922f600668f280228013012c38e917b0066002441b843b00a20064011404b8e3a45ec0198747199a03fc31e4049a3ca0b2c01140138b96034c0098b1c805707540ed8aa0804b02b4011c049004600940158435008d00ae012802b0132008c02480110202003402580970166013400f800500a202ec16f80a6809b0e84023879510da0f22012c63d0092100c0128787003d00960298024805700ac31e8c6f009100ae0248023051201e40154023804601b4037804d199901be03680290046012442f863c80db01240118a53001a02fc025809700fe099416e82fb002202cc1b68d010c79008e025806d00fe01240d080770046007c04c8097000a0284028800d0d3e029a011c09900da01fc0258077003e012431e809703420014789805100521a7c0068823063a01bc0488023011101de04c804b012e01fc024806d0476004431e8077001a1044789843f060a213c0ff804680ef01dc1eb81a1017e029c40e82e104ca1bcc342861b06da23544ac822d1ed501de1f683ef07ea0fe4008804d001a20bc440404b8096014e03b863c8097012438e8c6f0065012603686650096014c316804900ef1c7417d80328093024403b807f015600342e28085012e1b2c01583a700920f5c1fe87ef0342099416e837f016e0c2c1754077a28e037401540538cca0c7c316404b8c5a32c41ac802a809300a402688dc806702a404b803300920192019c0a900ca025c0088099106e03240198053100a0ecc03f80c30096106c6bf4033802220dc064806d07a206841f7862d0162007c186803307d21b8c13e80af0ab21e0400680890fde03e435788af116e232442c82631a3a028c15182f9008d00ce41b807701121e4c2c48033008d01de03f8011106e0324058801f061a01b41e881a107de170c07c80cd0f021e443c486af00ee22bc45b800d117223fc42c87ef1a3a2324025827704c6099413a86e10052233c1be8051018a123c27d87a3197e082414d85111d3214bc3488e00819b01fc41b83530186012c02383a91aed02c641b880507660e84058807e819331fc01e40b18186012c6bb40a9812e056c05480b10c7902fe2f1808e8163056c07f40a9812e20fc054809707be0214201842b05fa011a054c15b012e070405480b10cca02b41999195008d02c60ad80b0815320dc04b408f800a014203dc5c9091a185a025c091015601b2016cb3f03b62aca00dc4f51f463f02002c07b00962064002801108060f7c00d80bf008d0016016806d000a076c032404b805a01b4002806500f6012c0ed80108097019400f806d01e620ec343811b1b6900b6002806500f6007c295824100220dec1e68039001a0fcc081808901ee02a40e68029011e012c20f88d511ae3b340648091019a018c2b7802c819b0b3c32780970f42466a064c00500ca01ec00f824100220dec01c80a9039a023c00683f3079a14ac025841f11aa22840148ec904fe01fc04b82bd0d0a032412d8098809700a400882df00960a5c072402d91d623e40168513062a0392047c0111032023c05940a980f6001408186b880f70da403d40a79e2600a203dc23b1e26001431e91c9000a01940a6809900220de4006863d0cd600a400880050bea069c31e91fb099a04440a5809908ca1064196804b00fe125403d83cf04ca0c5c0da88d50b6e092c2a485f280ab0ed431e400582ea15fc066806d23f60264467802923ee03ec09e857f0336066401b80d10272141479584cf096a035c06685f510a216d406f83ad0b4e08c48fd833502b6070429580fd03ca084c02980e1012201546bb8dcf014e02a400240fd80a6385207dc13d0afe0ea407d833f0d3a011a07dc7c90afe04f48fb80fb2272188c2d284c11e5503ee1d4804681c3069c24685d50a8e0afa02bc0e100ae0c82076c46d18bd03861908d6308b639b204bc09701c22b4c07685b1157103b604b80e115a603942958013168a05d40ed8a9c81cb039402840e181c2025c076913f1539) (ReplayFast.packedGroup 6 0xa00dc07f015a02147b3800f010e40fc0d3801b097600a604880b3012e02b40578042803702b4042807f1ece021c0d3800f207e184c2048093012202cc0578243009212ec0464009810a01fc05680091ece03440434009801201fc00387d7010a006c02a8025810a02bc02280c30235006e00387dd0035002600387d701990016004804f0052001403f80250099002603c8009013e013c0148005010a02b4011807f015e1f2c39a895314c6015c017811880af031c0af8057002100968a7809f009e0014042802300fe02bc06280450fae01c40b081671a7e002408d84b3004901e60278005000e1f5c0624057816a030403380bd0d9a097a027d14f00fe021404980291a1a02bc00482f705e20ac4022804f033a02ac05a80be809f023c03c4029800a027c04280ad00fe02bc014805701a6046c06b80a70806025404e80090852022400883b90126184c60a825301aa013a06bc0871ecd015e0428029000a027c03f80ad015e0024069811b00aa022404e80a702a6447c1ed8057016900161ef8005013e02b40428429223e100c0a940d3813e02b4042823b0466054a002c09f012a00240598085004601fc0578d0d01a60324002809305620bdc05fc07f015a031405f87910f721bbc02086be800b027c0428023012a006406b81a5054e12cc00240d7815e02140118019008a046a069c09508020bc48cc842901260f6406e4079818e0f742fb8078810705e469f405388da014a02dc0ab01a501560018011008f035c06c40438b6e08e402387e4801b3d2405780070a8a153c7e6806b008614fc03d803b000e151402a854f001a1a840418d5f010a000c0bc807115da1f842d08e84801b001c2a2800d0316054c3f0838f0096023c00e400d800e151407080070a8a02bc7e6853f00d6153c021807b00e201a4071800d02de016a070c08502a101366a28ddb009a375a027ce551cb2013c729401b8e82006a06cc0d91ab1035e0b681791b49014e048806900a6018c0ad80d681631f7402540678112028c1d8405b810a000a029c09101663f3425b80a30b6e000c058853e806b000c0b28d9c80633a4c0188e83009e39d2018c05300ce0384749809702b63a8c0188e5f02ca05bc02d403181263f8c11f82491c82388c6fe8737083a196c8488d9103ee00d46be82790061019e0338ea481c33a4c73a80131ad1014e2ae80e101ca014c0338ea880a7014c73a40e582f635a40ad805f201a05c46d940e18aba056c0708d6902f63a3a070c09304aa397c0b5817700b7378402d8db281bf0f0c1de8429003d037608d801881b703b400140d982de3502019c3a3177e003c01940d781d613047948ef881ab000c0b78dac803b007461540998156022c04c403b80120042002c03b0009034e06a8004805300a4002403380660012015c02b000901ee03d80048037006c00240d181b20012065c0cb000902e605c80048043008400240cf89fe0012066c2cb0009032631d8004818f443c00240c58ad20012061cf83000903061528004817f449c00240bba2d2001205bcfc1000902d679080048167183c00240b18b060012057c581000902b62bb8004815717ac00240a990860012053c5ef0009028e2768004814320e4002409f908e001204ec6210009026630f8004812f186400240918c2a0012047c5cd0009022e2e580048113172400240858b1a0012041ce931ad20134741407f8b160012030c4f50009012e7df8004805f171c0024011802200ba024c7ad19b100f60b28d58804b009400240118022025a01cc1791a8900be01c8005005e45543438b5d16aa00f4597865d00a2082c025403d85f600be0178acb167a00f40ea8002807b2cf418d802f007a14b2017c005005e031c59e402f800a01240308409005e2cba030c00503d6076c558404982ea000a017c0050b9600bc5ae85ef0012018441c9115012e2d54028881d0ac500e60228b1e805f00e45588005005e012203ec119202501e65df817c80ef35540b68da080eb355472980131cb100ee2f590f900ea00ec27685eb094e03042208ce880e339546aa804d1cb101be3ba87e48047008c002406d80fa15e4001406586e20192033ce8f00a63a4a032c06b06dd018e25e809c80af021c05e828c80ab1a3461a401388c2004a029c45d0025013e22c8012809b119c00940478a960812022c301000900ce2e68fd7006e2532015c5810c2a183c865402984820a7c0778152804b18ec117402386c2000a00fc1a5034e00760158ac7039e2ab2008c4e300250036009801d12a619c2003c48300ae004a002c0050046322400f8011001a00cc03f83cf004a00140038389061e008c1f181a50bb225443ca80090b26028c19c8c8f012e02cc3648669112e00a41c084071fe60b42019c005000e0e24187802307c617644a8879518b2164a003c099000a008c2ec8033000e007c772871d002202cc0068065008e1e8c093804f008a0222023c08f0ca9011602a8004804b179c022401f80460a9c002400780463224002c023004a004401e8655000a20640128011004634ac0264005800a025c037806d00c600940118011007a1ae463d91c912a200cc003801708120722002c06f00c60094008801f004600f4032837b079a01c400683f3000a107c16f8047005207ec14a8051019e027a002c06f00e2003405f80250022)) (q (ReplayFast.packedGroup 5 0x1fc0568001002e114c05d87b90199000603f8091000a02bc04280ad0006001c05180b3000200240318d3508a2008405780ad00fe02cc04880050002028c0428003000e002403185070c8e18e403087db0dde0332004c1ab034a06a406d8119004d000603084b70146003c0058d3508a616dc31a863f1d9e000437740078122064c02083a30c82003c052850700c50016048800300fe02140038093000a0e94004801d0c8615340518cf48013000c03f8085000e02e4049400780061f6c0618003010a001c011801d017201b2003c00700061f3c3f1807f015a02140578031001200740408013071203c4008800c80270144016800d002203d455d87a31555004669f80131b6100366d5816d1ab9002600187db0189001e00187db00490016001807f010a02bc049839f000d000e00180a3000600143ee80c8800f17dc8094005800601fc04280af0012001c008804d000a0032008c46d1f9a14fc03d400d80fe02b4004800700d6003412e8003016a019c0228072801b021403640098012017c0018059019d0026042807f177e000c0448f608007022c001400582ca01c2001c00d003600240428003000a01fc05680af002200a400f8015003100a60018051024e049402f80650066130482181f103b62e6a00cc011001a002404280290005004600887c70095004601580b1003201fc00680850006006c0388167002200f200cc07f015a0024035800d06de006c0428003015e006402086410156069c0e384c90bb607da015c0a9016d00661278050801b022c03f8009015602bc7e6853f010a11b426485b7092a003403f8085015a41047b3400d80fe021400480531f960034056806900d6000c12e80190076011a00cc0e3007e009a00ac00900fe02b44a98015208e1f5c0428003015e006425b806100c604642fb802b0efa0f8c198914d0d3100a604b801901be02440598097015a02bc25b80630056039c8d0806e803701fc056800900d602140018dcf1b8a006c6ed803906e2017c0328de120660d246ef80291bae1c9404d8de301522cda014c47b0069006e05680850006411c01c400980b60024042800300fe00a401780370036373c01ac00302de00d201bcddb007237440098d42805f00a400480850006373c0b7802f006900a60568051010a000c0ae816502c600a43e58037008614d400d8da28087006c6d340379aae14d46ad4029810a000c0b2815d00fe368403a801b80fe0214057847b00fa00dc00b80ca8013001400480850006007c00d80ad015e010c01484bb205601142fb4043803600be3eb80248037002400d8085000600bc0b78082805f002400d808500ee) (ReplayFast.packedGroup 1 0x28404c805b00061f6c05d800100c2001425f84c100fe02b4035809100061f6c02e80c5076e0eec34a400180c2028c00280030fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27431 : (runProg 6 (evenMask 217) (s27431,get4 s27431 0) p27431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h72 h80 h98 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3216,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4196,Z924,Z924⟩,⟨(R u93 Z1581 93),(R Z5346 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2448 16),Z7534,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z177,Z3489,Z177,Z177⟩,⟨Z1116,Z4720,Z1116,Z1116⟩,⟨(R Z1866 u98 98),Z6070,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2591 49),(R (R Z7745 u34 34) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3715,Z491,Z491⟩,⟨Z1249,(R (R Z4809 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u109 Z2116 109),(R (R Z6538 u34 34) u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2818⟩,⟨⟨Z593,(R (R Z3998 u8 8) u72 72),Z593,Z593⟩,⟨(R (R Z1438 u20 20) u60 60),Z4927,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2280 124),Z7015,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z4296 u20 20),Z970,Z970⟩,⟨Z1647,(R Z5399 u20 20),Z1647,Z1647⟩,⟨(R Z2485 u80 80),(R (R Z7593 u34 34) u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3536,Z244,Z244⟩,⟨Z1144,(R (R Z4751 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7767 u34 34) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z511,Z3763,Z511,Z511⟩,⟨Z1322,(R (R Z4831 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2184 u98 98),Z6614,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z2842⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4028 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5064,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2312 45),(R (R Z7238 u34 34) u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2999⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u126 Z3306 126),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1024,Z4447,Z1024,Z1024⟩,⟨Z1789,Z5601,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R (R Z7650 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3579,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1177,(R (R Z4770 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z6266,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z547,Z3853,Z547,Z547⟩,⟨Z1359,(R (R Z4853 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2220,Z6756,Z2220,Z2220⟩,Z2867⟩,⟨⟨Z724,Z4079,Z724,Z724⟩,⟨(R u93 Z1490 93),Z5222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z7318,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z4551,Z1041,Z1041⟩,⟨Z1828,Z5966,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R Z7696 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3645,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1216,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1216,Z1216⟩,⟨Z2041,Z6422,Z2041,Z2041⟩,(R u126 Z2774 126)⟩,⟨⟨Z568,(R (R Z3975 u8 8) u72 72),Z568,Z568⟩,⟨Z1400,(R (R Z4885 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2244,(R (R Z6841 u34 34) u98 98),Z2244,Z2244⟩,Z2884⟩,⟨⟨(R u16 Z796 16),Z4136,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),Z5278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z7360 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3235,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z4219,Z931,Z931⟩,⟨(R u93 Z1591 93),(R Z5352 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2454 16),Z7549,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z187,Z3498,Z187,Z187⟩,⟨Z1120,(R (R Z4736 u8 8) u72 72),Z1120,Z1120⟩,⟨(R Z1870 u98 98),Z6086,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2605 113),(R (R Z7749 u34 34) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z498,Z3722,Z498,Z498⟩,⟨(R Z1253 u72 72),(R (R Z4815 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2136,(R (R Z6550 u34 34) u98 98),Z2136,Z2136⟩,Z2822⟩,⟨⟨Z600,(R (R Z4007 u8 8) u72 72),Z600,Z600⟩,⟨(R u124 Z1443 124),(R Z4947 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2284 124),Z7088,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨⟨Z35,(R u126 Z3294 126),Z35,Z35⟩,⟨Z980,Z4328,Z980,Z980⟩,⟨(R Z1655 u80 80),Z5420,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2491 49),Z7613,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z265,Z3546,Z265,Z265⟩,⟨Z1149,(R (R Z4755 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1964,Z6166,Z1964,Z1964⟩,⟨(R u124 Z2662 124),Z7785,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z524,Z3797,Z524,Z524⟩,⟨Z1336,(R (R Z4837 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z2188 u98 98),Z6638,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z2849⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4033 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1459 124),(R Z5073 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2317 109),Z7247,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3310,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z4488,Z1029,Z1029⟩,⟨(R u103 Z1798 103),Z5649,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),Z7666,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨Z1190,(R (R Z4774 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u103 Z2016 103),Z6350,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2734⟩,⟨⟨Z555,Z3861,Z555,Z555⟩,⟨Z1369,(R (R Z4859 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2230,Z6778,Z2230,Z2230⟩,Z2871⟩,⟨⟨(R Z773 u80 80),Z4088,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5243,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z7333 u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5994,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3671,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4794 u8 8) u20 20) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6458,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u126 Z2778 126)⟩,⟨⟨Z574,(R (R Z3980 u8 8) u72 72),Z574,Z574⟩,⟨Z1407,(R (R Z4893 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2251,(R (R Z6846 u34 34) u98 98),Z2251,Z2251⟩,Z2888⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4147,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5299,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2409 109),Z7382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3259 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4236,Z936,Z936⟩,⟨(R u93 Z1595 93),(R Z5368 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2467,Z7571,Z2467,Z2467⟩⟩,⟨⟨Z191,Z3505,Z191,Z191⟩,⟨Z1127,(R (R Z4740 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z6106,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R (R Z7753 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z502,Z3737,Z502,Z502⟩,⟨(R u93 Z1286 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R Z6565 u34 34) u98 98),Z2159,Z2159⟩,(R u103 Z2829 103)⟩,⟨⟨Z607,(R (R Z4012 u8 8) u72 72),Z607,Z607⟩,⟨Z1447,Z5003,Z1447,Z1447⟩,⟨Z2290,(R (R Z7135 u34 34) u98 98),Z2290,Z2290⟩,(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3298,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z4356,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5517,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z7641,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z282,Z3564,Z282,Z282⟩,⟨Z1160,(R (R Z4759 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1972 u98 98),(R (R Z6194 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 Z2669 124),Z7802,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z536,Z3818,Z536,Z536⟩,⟨Z1348,(R (R Z4842 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2199,Z6666,Z2199,Z2199⟩,Z2854⟩,⟨⟨Z696,(R (R Z4046 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1474 29),Z5111,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z7251 u34 34) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1033,Z4519,Z1033,Z1033⟩,⟨(R u103 Z1810 103),Z5719,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2520 113),Z7687,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3596,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1197,(R (R Z4779 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u103 Z2023 103),Z6378,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2763⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨Z1382,(R (R Z4864 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2236,(R (R Z6819 u34 34) u98 98),Z2236,Z2236⟩,Z2876⟩,⟨⟨(R u16 Z780 16),Z4107,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1503 29),Z5254,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7344,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3422,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1091,Z4651,Z1091,Z1091⟩,⟨Z1851,Z6034,Z1851,Z1851⟩,⟨(R u49 Z2577 49),(R (R Z7737 u34 34) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3677,Z465,Z465⟩,⟨Z1232,(R (R Z4800 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u103 Z2061 103),(R (R Z6494 u34 34) u98 98),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2787⟩,⟨⟨(R u16 Z578 16),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1411,Z4904,Z1411,Z1411⟩,⟨Z2260,Z6880,Z2260,Z2260⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z904 u20 20),Z4156,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5314 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7522 u34 34) u98 98),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),(R Z4258 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1624,(R Z5377 u20 20),Z1624,Z1624⟩,⟨Z2478,(R (R Z7588 u34 34) u98 98),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z221 65),Z3530,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R (R Z4745 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1940,(R (R Z6130 u34 34) u98 98),Z1940,Z1940⟩,⟨Z2628,(R (R Z7761 u34 34) u98 98),Z2628,Z2628⟩⟩,⟨⟨Z507,Z3758,Z507,Z507⟩,⟨Z1304,(R (R Z4826 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2166,Z6578,Z2166,Z2166⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z614 u80 80),(R (R Z4022 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5059,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z7157,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u124 Z3302 124) 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1020,Z4382,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7646 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1169,(R (R Z4764 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u103 Z2006 103),Z6246,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2677,Z7826,Z2677,Z2677⟩⟩,⟨⟨Z543,Z3826,Z543,Z543⟩,⟨Z1355,(R (R Z4848 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2211,Z6747,Z2211,Z2211⟩,Z2859⟩,⟨⟨(R Z719 u80 80),Z4052,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5126,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z7275,Z2329,Z2329⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z4531,Z1037,Z1037⟩,⟨Z1824,Z5743,Z1824,Z1824⟩,⟨(R u49 Z2524 49),(R (R Z7691 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3619,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1201,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1201,Z1201⟩,⟨(R u103 Z2027 103),Z6402,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2770⟩,⟨⟨Z564,Z3884,Z564,Z564⟩,⟨Z1389,(R (R Z4871 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2240,Z6831,Z2240,Z2240⟩,Z2880⟩,⟨⟨(R u16 Z787 16),Z4123,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1527 93),Z5261,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7355 u34 34) u98 98),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3455,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1107,Z4671,Z1107,Z1107⟩,⟨Z1861,Z6054,Z1861,Z1861⟩,⟨(R u49 Z2587 49),(R (R Z7741 u34 34) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨Z1240,(R (R Z4804 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,(R Z2810 u39 39)⟩,⟨⟨(R u16 Z582 16),(R (R Z3992 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,Z4912,Z1419,Z1419⟩,⟨Z2275,(R (R Z6992 u34 34) u98 98),Z2275,Z2275⟩,(R u113 Z2933 113)⟩,⟨⟨Z920,Z4171,Z920,Z920⟩,⟨(R u29 Z1566 29),(R Z5323 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7526 u34 34) u98 98),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3232,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z925,Z4199,Z925,Z925⟩,⟨(R u93 Z1582 93),(R Z5347 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2451 16),Z7546,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z181,Z3491,Z181,Z181⟩,⟨Z1117,(R (R Z4733 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1867 u98 98),Z6074,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2602 113),(R (R Z7746 u34 34) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,Z3716,Z492,Z492⟩,⟨(R Z1250 u72 72),(R (R Z4812 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u109 Z2121 109),(R (R Z6541 u34 34) u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z594,(R (R Z4002 u8 8) u72 72),Z594,Z594⟩,⟨(R (R Z1439 u20 20) u60 60),Z4928,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2281,Z7016,Z2281,Z2281⟩,(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u124 Z3291 124) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4314,Z971,Z971⟩,⟨Z1650,(R Z5408 u20 20),Z1650,Z1650⟩,⟨(R Z2486 u80 80),(R (R Z7595 u34 34) u98 98),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z247,Z3538,Z247,Z247⟩,⟨Z1145,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1145,Z1145⟩,⟨(R Z1949 u34 34),Z6154,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7768 u34 34) u98 98),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3793,Z512,Z512⟩,⟨Z1323,(R (R Z4832 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2185,Z6622,Z2185,Z2185⟩,Z2844⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4030 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1456,Z5066,Z1456,Z1456⟩,⟨(R u109 Z2313 109),Z7239,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3018⟩⟩,⟨⟨⟨Z88,(R u124 Z3307 124),Z88,Z88⟩,⟨Z1025,Z4456,Z1025,Z1025⟩,⟨(R Z1791 u39 39),Z5604,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),(R (R Z7651 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3581,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1179,(R (R Z4771 u8 8) u72 72),Z1179,Z1179⟩,⟨(R u103 Z2011 103),Z6270,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,⟨Z1360,(R (R Z4854 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2223,Z6768,Z2223,Z2223⟩,Z2868⟩,⟨⟨(R u16 Z729 16),Z4080,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1491 93),Z5224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z7320,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨Z1835,Z5974,Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z7711,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3649,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1223 u20 20),(R (R (R Z4790 u8 8) u20 20) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2042,Z6426,Z2042,Z2042⟩,(R u126 Z2775 126)⟩,⟨⟨(R u16 Z570 16),(R (R Z3976 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1402,(R (R Z4888 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2246,(R (R Z6842 u34 34) u98 98),Z2246,Z2246⟩,Z2885⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4140,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5279,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R (R Z7361 u34 34) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4220,Z932,Z932⟩,⟨(R u93 Z1592 93),(R Z5358 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2455 16),Z7550,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z188 u72 72),Z3500,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1121,(R (R Z4737 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z7750 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3724,Z499,Z499⟩,⟨Z1254,(R (R Z4816 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2152,(R (R Z6554 u34 34) u98 98),Z2152,Z2152⟩,(R u103 Z2823 103)⟩,⟨⟨Z601,(R (R Z4008 u8 8) u72 72),Z601,Z601⟩,⟨Z1444,Z4966,Z1444,Z1444⟩,⟨(R u124 Z2285 124),Z7121,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3295 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z4332,Z984,Z984⟩,⟨(R Z1656 u80 80),Z5427,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2492 49),Z7617,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3547,Z267,Z267⟩,⟨Z1154,(R (R Z4756 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1965,Z6170,Z1965,Z1965⟩,⟨(R u124 Z2663 124),Z7798,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z531,Z3799,Z531,Z531⟩,⟨Z1343,(R (R Z4838 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,Z2850⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4034 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5084 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z7248 u34 34) u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,Z4500,Z1030,Z1030⟩,⟨Z1800,Z5654,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z7667,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3591,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1193,(R (R Z4775 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u103 Z2020 103),(R (R Z6362 u34 34) u98 98),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2750⟩,⟨⟨Z556,Z3866,Z556,Z556⟩,⟨Z1370,(R (R Z4861 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2231,(R (R Z6796 u34 34) u98 98),Z2231,Z2231⟩,Z2872⟩,⟨⟨(R Z774 u80 80),Z4095,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5246,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7336,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1839 u34 34),Z6002,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2557 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3672,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1228,Z1228⟩,⟨(R u103 Z2057 103),Z6466,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2779⟩,⟨⟨Z575,(R (R Z3982 u8 8) u72 72),Z575,Z575⟩,⟨Z1408,(R (R Z4894 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2253,(R (R Z6847 u34 34) u98 98),Z2253,Z2253⟩,Z2889⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4148,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5302,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7502 u34 34) u98 98),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z4239,Z953,Z953⟩,⟨Z1604,(R Z5373 u20 20),Z1604,Z1604⟩,⟨Z2469,Z7576,Z2469,Z2469⟩⟩,⟨⟨(R Z192 u72 72),Z3506,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1131,(R (R Z4741 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6114,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),(R (R Z7757 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z503,Z3738,Z503,Z503⟩,⟨(R u93 Z1287 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u34 34),(R (R Z6566 u34 34) u98 98),(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R u103 Z2830 103)⟩,⟨⟨Z611,(R (R Z4014 u8 8) u72 72),Z611,Z611⟩,⟨(R u124 Z1448 124),Z5008,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2297 45),(R (R Z7136 u34 34) u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3299,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,Z4371,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z7643 u34 34) u98 98),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3566,Z283,Z283⟩,⟨Z1161,(R (R Z4761 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨(R u124 Z2671 124),Z7816,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z539,Z3821,Z539,Z539⟩,⟨Z1349,(R (R Z4843 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2203,Z6694,Z2203,Z2203⟩,Z2855⟩,⟨⟨Z714,(R (R Z4047 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1477 29),Z5115,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z7255 u34 34) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1034,Z4520,Z1034,Z1034⟩,⟨Z1815,Z5721,Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R (R Z7688 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3613,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1198,(R (R Z4780 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u103 Z2024 103),Z6382,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2764⟩,⟨⟨Z561,Z3881,Z561,Z561⟩,⟨Z1383,(R (R Z4867 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2237,Z6828,Z2237,Z2237⟩,Z2877⟩,⟨⟨(R u16 Z781 16),Z4108,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),Z5257,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z7345,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3427,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1095,Z4652,Z1095,Z1095⟩,⟨Z1852,Z6038,Z1852,Z1852⟩,⟨(R u49 Z2578 49),(R (R Z7738 u34 34) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3679,Z471,Z471⟩,⟨Z1234,(R (R Z4801 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u103 Z2062 103),Z6498,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2796⟩,⟨⟨Z579,(R (R (R Z3987 u8 8) u20 20) u72 72),Z579,Z579⟩,⟨Z1413,Z4907,Z1413,Z1413⟩,⟨(R u124 Z2271 124),(R (R Z6972 u34 34) u98 98),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z905 u20 20),Z4163,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5316 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z7523 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R Z4276 u20 20),Z967,Z967⟩,⟨(R u16 Z1625 16),(R Z5378 u20 20),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2482,(R (R Z7589 u34 34) u98 98),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R (R Z4746 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1945 u34 34),Z6134,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2649 u60 60),(R (R Z7762 u34 34) u98 98),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z508,Z3759,Z508,Z508⟩,⟨Z1307,(R (R Z4827 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2175,Z6586,Z2175,Z2175⟩,Z2835⟩,⟨⟨(R Z616 u80 80),(R (R Z4023 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1452 124),Z5061,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),Z7177,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u124 Z3303 124) 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,Z4383,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5555,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7647 u34 34) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z1170,(R (R Z4767 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u103 Z2007 103),(R (R Z6254 u34 34) u98 98),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z7828,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z3829,Z544,Z544⟩,⟨Z1356,(R (R Z4849 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2212,Z6748,Z2212,Z2212⟩,Z2860⟩,⟨⟨(R Z720 u80 80),Z4055,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z7277,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z4532,Z1038,Z1038⟩,⟨Z1825,Z5907,Z1825,Z1825⟩,⟨(R u49 Z2526 49),(R (R Z7692 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3620,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1203,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1203,Z1203⟩,⟨(R u103 Z2028 103),(R (R Z6410 u34 34) u98 98),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u126 Z2771 126)⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨Z1394,(R (R Z4872 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2241,Z6837,Z2241,Z2241⟩,Z2881⟩,⟨⟨(R u16 Z789 16),Z4124,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z5262,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R (R Z7356 u34 34) u98 98),Z2382,Z2382⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3456,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨Z1862,Z6058,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R (R Z7742 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨Z1242,(R (R Z4806 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z6530,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2815⟩,⟨⟨(R u16 Z583 16),(R (R Z3994 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1425,Z4923,Z1425,Z1425⟩,⟨(R u124 Z2276 124),(R (R Z6994 u34 34) u98 98),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u113 Z2934 113)⟩,⟨⟨Z921,Z4172,Z921,Z921⟩,⟨(R u29 Z1568 29),(R Z5335 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),(R (R Z7527 u34 34) u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3233,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4211,Z926,Z926⟩,⟨(R u93 Z1583 93),(R Z5348 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2452,Z7547,Z2452,Z2452⟩⟩,⟨⟨Z182,Z3493,Z182,Z182⟩,⟨Z1118,(R (R Z4734 u8 8) u72 72),Z1118,Z1118⟩,⟨(R Z1868 u98 98),Z6078,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2603 113),(R (R Z7747 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,Z3718,Z496,Z496⟩,⟨(R Z1251 u72 72),(R (R Z4813 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2122 109),(R (R Z6542 u34 34) u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2820⟩,⟨⟨Z595,(R (R Z4003 u8 8) u72 72),Z595,Z595⟩,⟨Z1441,(R Z4942 u20 20),Z1441,Z1441⟩,⟨(R u124 Z2282 124),Z7019,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3292 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4315,Z972,Z972⟩,⟨(R Z1653 u80 80),Z5418,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2487 u80 80),(R (R Z7596 u34 34) u98 98),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z255,Z3540,Z255,Z255⟩,⟨Z1147,(R (R Z4753 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1950 u34 34),Z6158,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7780,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z519,Z3794,Z519,Z519⟩,⟨Z1327,(R (R Z4833 u8 8) u72 72),Z1327,Z1327⟩,⟨(R Z2186 u98 98),Z6626,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2846⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4031 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1457 124),Z5069,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2314 109),Z7240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3308 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z4471,Z1027,Z1027⟩,⟨(R u103 Z1796 103),Z5607,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),Z7659,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,Z3582,Z298,Z298⟩,⟨Z1181,(R (R Z4772 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u103 Z2012 103),Z6278,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z550,Z3855,Z550,Z550⟩,⟨Z1362,(R (R Z4855 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2224,(R (R Z6769 u34 34) u98 98),Z2224,Z2224⟩,Z2869⟩,⟨⟨(R Z771 u80 80),Z4083,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5236,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R (R Z7322 u34 34) u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4576,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z5989 u34 34) u98 98),Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z7712,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3651,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4792 u8 8) u20 20) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2044,Z6434,Z2044,Z2044⟩,Z2776⟩,⟨⟨(R u16 Z571 16),(R (R Z3978 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1403,(R (R Z4889 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2247,(R (R Z6843 u34 34) u98 98),Z2247,Z2247⟩,Z2886⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4143,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5281,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2395 45),Z7377,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4227,Z933,Z933⟩,⟨(R u93 Z1593 93),(R Z5362 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2456,Z7551,Z2456,Z2456⟩⟩,⟨⟨(R Z189 u72 72),Z3501,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1124,(R (R Z4738 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6094,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),(R (R Z7751 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z3733,Z500,Z500⟩,⟨(R u29 Z1255 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u34 34),(R (R Z6558 u34 34) u98 98),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u103 Z2827 103)⟩,⟨⟨Z605,(R (R Z4010 u8 8) u72 72),Z605,Z605⟩,⟨Z1445,Z4984,Z1445,Z1445⟩,⟨(R u124 Z2287 124),(R (R Z7128 u34 34) u98 98),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3296 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z4334,Z985,Z985⟩,⟨(R Z1657 u80 80),Z5460,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2496 49),(R (R Z7633 u34 34) u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3550,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(R (R Z4757 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1966,Z6178,Z1966,Z1966⟩,⟨(R u124 Z2665 124),Z7799,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z533,Z3800,Z533,Z533⟩,⟨Z1345,(R (R Z4839 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2197,Z6650,Z2197,Z2197⟩,Z2851⟩,⟨⟨Z671,(R (R Z4035 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1470 29),Z5098,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z7249 u34 34) u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3318,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,Z4511,Z1031,Z1031⟩,⟨(R u103 Z1808 103),Z5712,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),Z7671,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3594,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1195,(R (R Z4777 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6366,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2756 u62 62)⟩,⟨⟨Z557,Z3868,Z557,Z557⟩,⟨Z1375,(R (R Z4862 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2232,(R (R Z6808 u34 34) u98 98),Z2232,Z2232⟩,Z2873⟩,⟨⟨Z776,Z4099,Z776,Z776⟩,⟨(R u29 Z1501 29),Z5247,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z7341,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨Z139,Z3382,Z139,Z139⟩,⟨(R u93 Z1082 93),Z4608,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z6014,Z1849,Z1849⟩,⟨(R Z2574 u98 98),(R (R Z7735 u34 34) u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z455,Z3674,Z455,Z455⟩,⟨Z1229,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1229,Z1229⟩,⟨(R u103 Z2058 103),Z6470,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u16 Z576 16),(R (R Z3983 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1409,(R (R Z4897 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2255,Z6855,Z2255,Z2255⟩,Z2891⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4151,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z7511,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z957 u20 20),Z4240,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1606,(R Z5375 u20 20),Z1606,Z1606⟩,⟨Z2472,(R (R Z7578 u34 34) u98 98),Z2472,Z2472⟩⟩,⟨⟨(R Z193 u72 72),Z3527,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,(R (R Z4742 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6118,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z7758 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z504,Z3739,Z504,Z504⟩,⟨(R u93 Z1292 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2161 u34 34),Z6570,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2831⟩,⟨⟨(R Z612 u80 80),(R (R Z4015 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z5011,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2298 45),Z7152,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z4375,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7644 u34 34) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3568,Z290,Z290⟩,⟨Z1165,(R (R Z4762 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1975 u98 98),Z6218,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u124 Z2672 124),Z7819,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨Z1353,(R (R Z4844 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2209,Z6698,Z2209,Z2209⟩,Z2856⟩,⟨⟨Z715,(R (R Z4048 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1483 29),Z5120,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z7256 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z4527,Z1035,Z1035⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨Z2522,(R (R Z7689 u34 34) u98 98),Z2522,Z2522⟩⟩,⟨⟨Z343,Z3614,Z343,Z343⟩,⟨Z1199,(R (R Z4783 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u103 Z2025 103),Z6386,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u126 Z2768 126)⟩,⟨⟨Z562,Z3882,Z562,Z562⟩,⟨Z1386,(R (R Z4869 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2238,(R (R Z6829 u34 34) u98 98),Z2238,Z2238⟩,Z2878⟩,⟨⟨(R u16 Z783 16),Z4119,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1506 29),Z5258,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7353 u34 34) u98 98),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3451,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,Z4656,Z1101,Z1101⟩,⟨Z1853,Z6046,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R Z7739 u34 34) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z472,Z3691,Z472,Z472⟩,⟨Z1236,(R (R Z4802 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u103 Z2064 103),Z6506,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2808 u39 39)⟩,⟨⟨Z580,(R (R (R Z3988 u8 8) u20 20) u72 72),Z580,Z580⟩,⟨Z1414,Z4910,Z1414,Z1414⟩,⟨Z2272,Z6981,Z2272,Z2272⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z906 u20 20),Z4164,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5317 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z7524 u34 34) u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3273,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R Z4288 u20 20),Z968,Z968⟩,⟨(R u16 Z1626 16),(R Z5386 u20 20),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2483 u80 80),(R (R Z7590 u34 34) u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z4747 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1946 u34 34),Z6138,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7763 u34 34) u98 98),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z3761,Z509,Z509⟩,⟨Z1309,(R (R Z4828 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2178,Z6602,Z2178,Z2178⟩,Z2840⟩,⟨⟨(R Z617 u80 80),(R (R Z4024 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1453,Z5062,Z1453,Z1453⟩,⟨(R u45 Z2305 45),(R (R Z7178 u34 34) u98 98),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z3304 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z4388,Z1022,Z1022⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R (R Z7648 u34 34) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1172,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1172,Z1172⟩,⟨(R u103 Z2008 103),Z6258,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2708 113),Z7829,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z545,Z3830,Z545,Z545⟩,⟨Z1357,(R (R Z4850 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2217,Z6753,Z2217,Z2217⟩,Z2864⟩,⟨⟨(R Z721 u80 80),Z4056,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5139,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z7291,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z4536,Z1039,Z1039⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R (R Z7693 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3642,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1205,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1205,Z1205⟩,⟨(R u103 Z2029 103),Z6414,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2772⟩,⟨⟨(R u16 Z566 16),Z3886,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1395,(R (R Z4875 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2242,(R (R Z6839 u34 34) u98 98),Z2242,Z2242⟩,Z2882⟩,⟨⟨(R u16 Z790 16),Z4131,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),Z5264,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R (R Z7357 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨Z175,Z3458,Z175,Z175⟩,⟨Z1111,Z4676,Z1111,Z1111⟩,⟨Z1863,(R (R Z6062 u34 34) u98 98),Z1863,Z1863⟩,⟨(R u49 Z2589 49),(R (R Z7743 u34 34) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z3712,Z488,Z488⟩,⟨Z1245,(R (R Z4807 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u109 Z2110 109),(R (R Z6533 u34 34) u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u16 Z584 16),(R (R Z3995 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4924,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2277,(R (R Z6999 u34 34) u98 98),Z2277,Z2277⟩,(R u113 Z2939 113)⟩,⟨⟨Z922,Z4175,Z922,Z922⟩,⟨(R u29 Z1569 29),(R Z5341 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R (R Z7529 u34 34) u98 98),Z2435,Z2435⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3234,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,Z4212,Z927,Z927⟩,⟨(R u93 Z1590 93),(R Z5351 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),Z7548,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z183,Z3495,Z183,Z183⟩,⟨Z1119,(R (R (R Z4735 u8 8) u20 20) u72 72),Z1119,Z1119⟩,⟨Z1869,Z6082,Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R Z7748 u34 34) u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z497,Z3719,Z497,Z497⟩,⟨(R Z1252 u72 72),(R (R Z4814 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2133,(R (R Z6546 u34 34) u98 98),Z2133,Z2133⟩,(R u103 Z2821 103)⟩,⟨⟨Z599,(R (R Z4006 u8 8) u72 72),Z599,Z599⟩,⟨Z1442,(R Z4945 u20 20),Z1442,Z1442⟩,⟨Z2283,Z7021,Z2283,Z2283⟩,(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3293 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z4316,Z979,Z979⟩,⟨Z1654,Z5419,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z7612,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z256,Z3545,Z256,Z256⟩,⟨Z1148,(R (R Z4754 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u124 Z2659 124),Z7781,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z522,Z3795,Z522,Z522⟩,⟨Z1330,(R (R Z4834 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2187 u98 98),Z6630,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2847⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4032 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1458 124),Z5072,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z7246,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3309 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1028,Z4472,Z1028,Z1028⟩,⟨(R u103 Z1797 103),Z5613,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2515 113),Z7660,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3585,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1184,(R (R Z4773 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u103 Z2013 103),Z6289,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z551,Z3857,Z551,Z551⟩,⟨Z1368,(R (R Z4858 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2229,Z6771,Z2229,Z2229⟩,Z2870⟩,⟨⟨(R Z772 u80 80),Z4087,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),Z5238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z7332,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3084 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4587,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z5990 u34 34) u98 98),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7714,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3652,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4793 u8 8) u20 20) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2047,(R (R Z6454 u34 34) u98 98),Z2047,Z2047⟩,(R u126 Z2777 126)⟩,⟨⟨Z573,(R (R Z3979 u8 8) u72 72),Z573,Z573⟩,⟨Z1406,(R (R Z4890 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2249,(R (R Z6845 u34 34) u98 98),Z2249,Z2249⟩,Z2887⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4144,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5294,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z7380,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4231,Z934,Z934⟩,⟨(R u93 Z1594 93),(R Z5363 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,Z7567,Z2466,Z2466⟩⟩,⟨⟨(R Z190 u72 72),Z3503,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1125,(R (R Z4739 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 Z1905 109),Z6098,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R (R Z7752 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z3735,Z501,Z501⟩,⟨(R u93 Z1281 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u34 34),(R (R Z6562 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z2828⟩,⟨⟨Z606,(R (R Z4011 u8 8) u72 72),Z606,Z606⟩,⟨(R u124 Z1446 124),Z5002,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2288 124),(R (R Z7130 u34 34) u98 98),(R u124 Z2288 124),(R u124 Z2288 124)⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3297 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z4336,Z986,Z986⟩,⟨(R Z1658 u80 80),Z5510,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2497 49),Z7636,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z281,Z3563,Z281,Z281⟩,⟨Z1158,(R (R Z4758 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1971 u98 98),Z6182,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z2668 124),Z7801,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z534,Z3811,Z534,Z534⟩,⟨Z1347,(R (R Z4840 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2198,Z6658,Z2198,Z2198⟩,Z2853⟩,⟨⟨(R u16 Z682 16),(R (R Z4036 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z7250 u34 34) u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1032,Z4516,Z1032,Z1032⟩,⟨(R u103 Z1809 103),Z5718,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),Z7672,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3595,Z340,Z340⟩,⟨Z1196,(R (R Z4778 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u103 Z2022 103),Z6374,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z2762 126)⟩,⟨⟨Z559,Z3875,Z559,Z559⟩,⟨Z1380,(R (R Z4863 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2235,Z6817,Z2235,Z2235⟩,Z2874⟩,⟨⟨(R u16 Z778 16),Z4104,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1502 29),Z5249,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R (R Z7343 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨(R u93 Z1083 93),Z4619,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R (R Z7736 u34 34) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3675,Z459,Z459⟩,⟨Z1231,(R (R Z4799 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u103 Z2059 103),Z6489,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2783⟩,⟨⟨(R u16 Z577 16),(R (R Z3984 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1410,(R (R Z4900 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2257,Z6877,Z2257,Z2257⟩,Z2892⟩,⟨⟨Z883,Z4155,Z883,Z883⟩,⟨(R u29 Z1554 29),(R Z5313 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z7515,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3263 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4251,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1623 16),(R Z5376 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2475,Z7581,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,(R (R Z4744 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1924,Z6126,Z1924,Z1924⟩,⟨Z2626,(R (R Z7760 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,⟨(R u93 Z1293 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u34 34),Z6574,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z613 u80 80),(R (R Z4016 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1450,Z5053,Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z7156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u124 Z3301 124) 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z4380,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5535,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7645 u34 34) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3569,Z291,Z291⟩,⟨Z1167,(R (R Z4763 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u103 Z2004 103),Z6242,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2674 124),Z7822,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z542,Z3825,Z542,Z542⟩,⟨Z1354,(R (R Z4845 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2210,(R (R Z6721 u34 34) u98 98),Z2210,Z2210⟩,Z2858⟩,⟨⟨(R Z718 u80 80),Z4051,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5121,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7272,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1036,Z4528,Z1036,Z1036⟩,⟨Z1823,Z5742,Z1823,Z1823⟩,⟨(R u49 Z2523 49),(R (R Z7690 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3615,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1200,Z1200⟩,⟨(R u103 Z2026 103),Z6398,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u126 Z2769 126)⟩,⟨⟨Z563,Z3883,Z563,Z563⟩,⟨Z1388,(R (R Z4870 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,Z2879⟩,⟨⟨(R u16 Z784 16),Z4120,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1508 29),Z5259,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R (R Z7354 u34 34) u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3452,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,Z4660,Z1105,Z1105⟩,⟨Z1854,Z6050,Z1854,Z1854⟩,⟨(R u49 Z2586 49),(R (R Z7740 u34 34) u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z475,Z3707,Z475,Z475⟩,⟨Z1238,(R (R Z4803 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2082 u72 72),Z6518,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2809⟩,⟨⟨Z581,(R (R Z3990 u8 8) u72 72),Z581,Z581⟩,⟨Z1416,Z4911,Z1416,Z1416⟩,⟨(R u124 Z2274 124),(R (R Z6982 u34 34) u98 98),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z907 u20 20),Z4167,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5318 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7525 u34 34) u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3274,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z4292 u20 20),Z969,Z969⟩,⟨Z1628,(R Z5397 u20 20),Z1628,Z1628⟩,⟨(R Z2484 u80 80),(R (R Z7592 u34 34) u98 98),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z4750 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1947 u34 34),Z6142,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2651 u20 20),(R (R Z7765 u34 34) u98 98),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z510,Z3762,Z510,Z510⟩,⟨Z1321,(R (R Z4829 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z2183 u98 98),Z6606,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2841⟩,⟨⟨Z618,(R (R Z4027 u8 8) u72 72),Z618,Z618⟩,⟨(R u124 Z1454 124),Z5063,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2306 45),Z7180,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3305 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z4444,Z1023,Z1023⟩,⟨(R Z1788 u39 39),Z5599,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),(R (R Z7649 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3578,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1175,(R (R Z4769 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u103 Z2009 103),Z6262,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2713 113),Z7831,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z546,Z3847,Z546,Z546⟩,⟨Z1358,(R (R Z4852 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2219,(R (R Z6754 u34 34) u98 98),Z2219,Z2219⟩,Z2866⟩,⟨⟨Z722,Z4067,Z722,Z722⟩,⟨(R u93 Z1489 93),Z5144,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z7313,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z4540,Z1040,Z1040⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u49 Z2531 49),(R (R Z7695 u34 34) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z3644,Z406,Z406⟩,⟨Z1210,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1210,Z1210⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,Z2773⟩,⟨⟨Z567,(R (R Z3974 u8 8) u72 72),Z567,Z567⟩,⟨Z1396,(R (R Z4884 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2243,(R (R Z6840 u34 34) u98 98),Z2243,Z2243⟩,Z2883⟩,⟨⟨(R u16 Z793 16),Z4132,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5267,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2385 45),(R (R Z7358 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨Z176,Z3488,Z176,Z176⟩,⟨Z1114,Z4691,Z1114,Z1114⟩,⟨(R Z1865 u98 98),Z6066,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2590 49),(R (R Z7744 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,Z3713,Z489,Z489⟩,⟨(R Z1248 u72 72),(R (R Z4808 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2115 109),(R (R Z6534 u34 34) u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2817⟩,⟨⟨Z585,(R (R Z3996 u8 8) u72 72),Z585,Z585⟩,⟨(R (R Z1437 u20 20) u60 60),Z4926,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2278 124),(R (R Z7000 u34 34) u98 98),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z2942 u125 125)⟩,⟨⟨Z923,Z4187,Z923,Z923⟩,⟨(R u93 Z1580 93),(R Z5345 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2442 16),(R (R Z7530 u34 34) u98 98),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27431 ok27431)
